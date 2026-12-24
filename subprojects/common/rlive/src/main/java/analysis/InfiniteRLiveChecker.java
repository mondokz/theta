/*
 *  Copyright 2026 Budapest University of Technology and Economics
 *
 *  Licensed under the Apache License, Version 2.0 (the "License");
 *  you may not use this file except in compliance with the License.
 *  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 *  Unless required by applicable law or agreed to in writing, software
 *  distributed under the License is distributed on an "AS IS" BASIS,
 *  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *  See the License for the specific language governing permissions and
 *  limitations under the License.
 */

package analysis;

import static hu.bme.mit.theta.core.type.booltype.BoolExprs.False;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.True;
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.*;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.*;

import hu.bme.mit.theta.analysis.Action;
import hu.bme.mit.theta.analysis.Cex;
import hu.bme.mit.theta.analysis.Prec;
import hu.bme.mit.theta.analysis.State;
import hu.bme.mit.theta.analysis.Trace;
import hu.bme.mit.theta.analysis.algorithm.Proof;
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker;
import hu.bme.mit.theta.analysis.algorithm.SafetyResult;
import hu.bme.mit.theta.analysis.algorithm.bounded.MonolithicExpr;
import hu.bme.mit.theta.common.logging.Logger;
import hu.bme.mit.theta.core.decl.Decl;
import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.model.ImmutableValuation;
import hu.bme.mit.theta.core.model.Valuation;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.LitExpr;
import hu.bme.mit.theta.core.type.Type;
import hu.bme.mit.theta.core.type.anytype.PrimeExpr;
import hu.bme.mit.theta.core.type.booltype.BoolLitExpr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.inttype.IntLitExpr;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.core.utils.ExprUtils;
import hu.bme.mit.theta.core.utils.PathUtils;
import hu.bme.mit.theta.core.utils.indexings.VarIndexingFactory;
import hu.bme.mit.theta.solver.Solver;
import hu.bme.mit.theta.solver.SolverFactory;
import hu.bme.mit.theta.sts.STS;
import hu.bme.mit.theta.sts.analysis.StsAction;
import hu.bme.mit.theta.sts.analysis.config.StsConfig;
import hu.bme.mit.theta.sts.analysis.config.StsConfigBuilder;
import java.math.BigInteger;
import java.util.*;

/**
 * Sound infinite-state liveness checker extending the rlive shoal framework with well-founded
 * ranking functions and recurrent-set non-termination witnesses. Uses predicate-abstraction CEGAR
 * ({@code PRED_CART + SEQ_ITP}) for reachability queries, and SMT-verified well-founded shoals
 * {@code (S, R)} to block infinite sets of terminating states in one step.
 *
 * <p>Uses the same Büchi convention as {@link RLiveChecker}: {@code monolithicExpr.getPropExpr()}
 * is the bad event {@code b}, and this checker verifies {@code FG (!b)}. Returns {@code Unknown}
 * rather than an unsound verdict if neither a proof nor a counterexample witness is found.
 */
public class InfiniteRLiveChecker<P extends Prec> implements SafetyChecker<Proof, Cex, P> {

    private final MonolithicExpr monolithicExpr;
    private final SolverFactory solverFactory;
    private final Logger logger;
    private final int maxIterations;

    private final List<VarDecl<?>> stateVars;
    private final List<VarDecl<IntType>> intVars;
    private final List<VarDecl<BoolType>> boolVars;
    private final List<BigInteger> extractedConstants;

    private final List<Expr<BoolType>> shoals = new ArrayList<>();
    private final Set<Expr<BoolType>> shoalSet = new HashSet<>();
    private final List<String> discoveredProofLog = new ArrayList<>();
    private Solver sharedSolver;

    public InfiniteRLiveChecker(
            final MonolithicExpr monolithicExpr,
            final SolverFactory solverFactory,
            final Logger logger) {
        this(monolithicExpr, solverFactory, logger, 40);
    }

    @SuppressWarnings("unchecked")
    public InfiniteRLiveChecker(
            final MonolithicExpr monolithicExpr,
            final SolverFactory solverFactory,
            final Logger logger,
            final int maxIterations) {
        this.monolithicExpr =
                new MonolithicExpr(
                        monolithicExpr.getInitExpr(),
                        monolithicExpr.getTransExpr(),
                        Not(monolithicExpr.getPropExpr()));
        this.solverFactory = solverFactory;
        this.logger = logger;
        this.maxIterations = maxIterations;

        this.stateVars = List.copyOf(this.monolithicExpr.getVars());
        this.intVars = new ArrayList<>();
        this.boolVars = new ArrayList<>();
        for (VarDecl<?> v : stateVars) {
            if (v.getType() instanceof IntType) {
                intVars.add((VarDecl<IntType>) v);
            } else if (v.getType() instanceof BoolType) {
                boolVars.add((VarDecl<BoolType>) v);
            }
        }
        this.extractedConstants = extractIntConstants(this.monolithicExpr);
    }

    public List<String> getDiscoveredProofLog() {
        return Collections.unmodifiableList(discoveredProofLog);
    }

    private Expr<BoolType> currentShoal() {
        return shoals.isEmpty() ? False() : Or(shoals);
    }

    private boolean addShoal(final Expr<BoolType> shoal, final String description) {
        if (shoal != null && !shoal.equals(False()) && shoalSet.add(shoal)) {
            shoals.add(shoal);
            discoveredProofLog.add(description);
            logger.write(Logger.Level.SUBSTEP, "Added well-founded shoal: %s%n", description);
            return true;
        }
        return false;
    }

    @Override
    public SafetyResult<Proof, Cex> check(final P prec) {
        return check();
    }

    public SafetyResult<Proof, Cex> check() {
        final Expr<BoolType> init = monolithicExpr.getInitExpr();
        final Expr<BoolType> trans = monolithicExpr.getTransExpr();
        final Expr<BoolType> q = monolithicExpr.getPropExpr();

        try (Solver solver = solverFactory.createSolver()) {
            this.sharedSolver = solver;
            for (int iter = 0; iter < maxIterations; iter++) {
                final Expr<BoolType> c = currentShoal();
                final Expr<BoolType> cPrime = ExprUtils.applyPrimes(c, VarIndexingFactory.indexing(1));
                final STS reachQuery =
                        new STS(And(init, Not(c)), And(trans, Not(c), Not(cPrime)), Or(q, c));

                final SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> reachRes =
                        checkReachabilityPred(reachQuery);

                if (reachRes.isSafe()) {
                    return SafetyResult.safe(new InvariantForRlive(currentShoal()));
                }

                final Trace<Valuation, StsAction> trace = reachRes.asUnsafe().getCex();
                final Optional<Valuation> sBadOpt =
                        concretizeReachableBadState(init, trans, q, c, trace.getStates().size() - 1);
                if (sBadOpt.isEmpty()) {
                    return SafetyResult.unknown();
                }
                final Valuation sBad = sBadOpt.get();

                // 1. Check for a concrete finite lasso or an infinite-state recurrent set from sBad.
                if (hasConcreteLasso(sBad, trans, q, c) || hasRecurrentSet(sBad, trans, q, c)) {
                    return SafetyResult.unsafe(trace, new InvariantForRlive(False()));
                }

                // 2. Synthesize a well-founded shoal covering sBad (or a reachable successor phase).
                if (synthesizeShoalAlongPath(sBad, trans, q, c)) {
                    continue;
                }

                // Cannot prove or disprove soundly within candidate templates.
                return SafetyResult.unknown();
            }
            return SafetyResult.unknown();
        } catch (Exception e) {
            throw new RuntimeException(e);
        } finally {
            this.sharedSolver = null;
        }
    }

    /**
     * Checks whether a concrete bounded walk from {@code start} revisits a state with at least one
     * {@code !q} state on the cycle.
     */
    private boolean hasConcreteLasso(
            final Valuation start,
            final Expr<BoolType> trans,
            final Expr<BoolType> q,
            final Expr<BoolType> c) {
        final List<Valuation> path = new ArrayList<>();
        final Map<Valuation, Integer> indexMap = new HashMap<>();
        Valuation curr = start;
        path.add(curr);
        indexMap.put(curr, 0);

        for (int step = 0; step < 16; step++) {
            final Optional<Valuation> nextOpt = findConcreteSuccessor(curr, trans, c, false, q);
            if (nextOpt.isEmpty()) {
                return false;
            }
            final Valuation next = nextOpt.get();
            final Integer loopStart = indexMap.get(next);
            if (loopStart != null) {
                for (int i = loopStart; i < path.size(); i++) {
                    if (isNotQ(path.get(i), q)) {
                        discoveredProofLog.add(
                                "Concrete lasso detected at step "
                                        + step
                                        + " loopStart="
                                        + loopStart
                                        + " state="
                                        + path.get(i)
                                        + " q="
                                        + q);
                        return true;
                    }
                }
                return false;
            }
            indexMap.put(next, path.size());
            path.add(next);
            curr = next;
        }
        return false;
    }

    /**
     * Soundly detects unbounded non-termination via a linear recurrent set {@code U(V)}:
     * {@code start in U}, {@code forall V. U(V) => !q(V)}, and
     * {@code forall V. U(V) => T(V, V + delta) && U(V + delta)}.
     */
    private boolean hasRecurrentSet(
            final Valuation start,
            final Expr<BoolType> trans,
            final Expr<BoolType> q,
            final Expr<BoolType> c) {
        final Optional<Valuation> nextOpt = findConcreteSuccessor(start, trans, c, true, q);
        if (nextOpt.isEmpty()) {
            return false;
        }
        final Valuation next = nextOpt.get();

        final Map<VarDecl<IntType>, BigInteger> deltas = new HashMap<>();
        final List<Expr<BoolType>> uConjuncts = new ArrayList<>();

        for (VarDecl<IntType> v : intVars) {
            final BigInteger v0 = getIntVal(start, v);
            final BigInteger v1 = getIntVal(next, v);
            if (v0 == null || v1 == null) {
                return false;
            }
            final BigInteger d = v1.subtract(v0);
            deltas.put(v, d);
            if (d.signum() > 0) {
                uConjuncts.add(Geq(v.getRef(), Int(v0)));
            } else if (d.signum() < 0) {
                uConjuncts.add(Leq(v.getRef(), Int(v0)));
            } else {
                uConjuncts.add(Eq(v.getRef(), Int(v0)));
            }
        }
        for (VarDecl<BoolType> b : boolVars) {
            final Boolean b0 = getBoolVal(start, b);
            final Boolean b1 = getBoolVal(next, b);
            if (b0 == null || !Objects.equals(b0, b1)) {
                return false;
            }
            uConjuncts.add(b0 ? b.getRef() : Not(b.getRef()));
        }

        if (uConjuncts.isEmpty()) {
            return false;
        }
        final Expr<BoolType> u = And(uConjuncts);

        // Check 1: forall V. U(V) => !q(V)
        if (!isUnsat(And(u, q))) {
            return false;
        }

        // Check 2: forall V. U(V) => T(V, V + delta) && U(V + delta)
        final Expr<BoolType> transDelta = substitutePrimesWithDelta(trans, deltas);
        final Expr<BoolType> uPrime = ExprUtils.applyPrimes(u, VarIndexingFactory.indexing(1));
        final Expr<BoolType> uDelta = substitutePrimesWithDelta(uPrime, deltas);
        if (isUnsat(And(u, Not(And(transDelta, uDelta))))) {
            discoveredProofLog.add("Recurrent set witness: U=" + u + ", delta=" + deltas);
            logger.write(Logger.Level.SUBSTEP, "Proved UNSAFE via recurrent set %s%n", u);
            return true;
        }
        return false;
    }

    /**
     * Tries to synthesize a well-founded shoal covering {@code sBad}. For multi-phase systems
     * where {@code sBad} transitions into a deeper phase not yet in {@code C}, walks forward to
     * synthesize the deeper phase's shoal first.
     */
    private boolean synthesizeShoalAlongPath(
            final Valuation sBad,
            final Expr<BoolType> trans,
            final Expr<BoolType> q,
            final Expr<BoolType> c) {
        if (trySynthesizeShoalFor(sBad, trans, q, c)) {
            return true;
        }
        // Walk forward along !C to find a downstream phase that can be proved first.
        Valuation curr = sBad;
        final Set<Valuation> seen = new HashSet<>();
        seen.add(curr);
        for (int depth = 0; depth < 12; depth++) {
            final Optional<Valuation> nextOpt = findConcreteSuccessor(curr, trans, c, false, q);
            if (nextOpt.isEmpty() || !seen.add(nextOpt.get())) {
                break;
            }
            curr = nextOpt.get();
            if (trySynthesizeShoalFor(curr, trans, q, c)) {
                return true;
            }
        }
        return false;
    }

    private boolean trySynthesizeShoalFor(
            final Valuation target,
            final Expr<BoolType> trans,
            final Expr<BoolType> q,
            final Expr<BoolType> c) {
        final List<Expr<IntType>> nonTrivialRankings = generateNonTrivialRankingCandidates();

        // Tier 1: Global regions (True, R >= 0, non-negativity of int vars) with non-trivial R
        for (Expr<IntType> r : nonTrivialRankings) {
            for (Expr<BoolType> s : generateGlobalRegions(target, r)) {
                if (evalHolds(s, target) && isValidWellFoundedShoal(s, r, trans, q, c)) {
                    if (addShoal(s, "S=(" + s + "), R=(" + r + ")")) {
                        return true;
                    }
                }
            }
        }

        // Tier 2: Mode/phase-scoped regions with non-trivial R (handles multi-phase countdowns)
        for (Expr<IntType> r : nonTrivialRankings) {
            for (Expr<BoolType> s : generateScopedRegions(target, r)) {
                if (evalHolds(s, target) && isValidWellFoundedShoal(s, r, trans, q, c)) {
                    if (addShoal(s, "S=(" + s + "), R=(" + r + ")")) {
                        return true;
                    }
                }
            }
        }

        // Tier 3: 1-step escape shoals (R = 0) into already-blocked shoals C
        final Expr<IntType> zero = Int(0);
        for (Expr<BoolType> s : generateGlobalRegions(target, zero)) {
            if (evalHolds(s, target) && isValidWellFoundedShoal(s, zero, trans, q, c)) {
                if (addShoal(s, "S=(" + s + "), R=(0)")) {
                    return true;
                }
            }
        }
        for (Expr<BoolType> s : generateScopedRegions(target, zero)) {
            if (evalHolds(s, target) && isValidWellFoundedShoal(s, zero, trans, q, c)) {
                if (addShoal(s, "S=(" + s + "), R=(0)")) {
                    return true;
                }
            }
        }
        return false;
    }

    /**
     * Verifies the two quantifier-free well-founded shoal obligations:
     * (WF1) {@code S(V) && !q(V) => R(V) >= 0}
     * (WF2) {@code S(V) && T(V,V') => C(V') || (S(V') && (!q(V) => R(V') < R(V)) && (q(V) => R(V') <= R(V)))}
     */
    private boolean isValidWellFoundedShoal(
            final Expr<BoolType> s,
            final Expr<IntType> r,
            final Expr<BoolType> trans,
            final Expr<BoolType> q,
            final Expr<BoolType> c) {
        // (WF1): S && !q && R < 0 must be UNSAT
        if (!isUnsat(And(s, Not(q), Lt(r, Int(0))))) {
            return false;
        }

        // (WF2): check that every step from S either enters C' or stays in S with valid R progress
        final Expr<BoolType> sPrime = ExprUtils.applyPrimes(s, VarIndexingFactory.indexing(1));
        final Expr<BoolType> cPrime = ExprUtils.applyPrimes(c, VarIndexingFactory.indexing(1));
        final Expr<IntType> rPrime = ExprUtils.applyPrimes(r, VarIndexingFactory.indexing(1));

        final Expr<BoolType> stayProgress =
                And(sPrime, Imply(Not(q), Lt(rPrime, r)), Imply(q, Leq(rPrime, r)));
        final Expr<BoolType> badStep = And(s, trans, Not(cPrime), Not(stayProgress));
        return isUnsat(badStep);
    }

    private List<Expr<IntType>> generateNonTrivialRankingCandidates() {
        final List<Expr<IntType>> candidates = new ArrayList<>();
        // Single-variable linear ranking functions: v, -v, K - v
        for (VarDecl<IntType> v : intVars) {
            candidates.add(v.getRef());
            candidates.add(Neg(v.getRef()));
            for (BigInteger k : extractedConstants) {
                if (k.signum() > 0) {
                    candidates.add(Sub(Int(k), v.getRef()));
                }
            }
        }
        // Two-variable sums/differences: v1 + v2, v1 - v2, v2 - v1
        for (int i = 0; i < intVars.size(); i++) {
            for (int j = i + 1; j < intVars.size(); j++) {
                final var v1 = intVars.get(i).getRef();
                final var v2 = intVars.get(j).getRef();
                candidates.add(Add(v1, v2));
                candidates.add(Sub(v1, v2));
                candidates.add(Sub(v2, v1));
            }
        }
        return candidates;
    }

    private List<Expr<BoolType>> generateGlobalRegions(
            final Valuation target, final Expr<IntType> r) {
        final List<Expr<BoolType>> regions = new ArrayList<>();
        final Expr<BoolType> rNonNeg = Geq(r, Int(0));
        regions.add(True());
        regions.add(rNonNeg);

        final List<Expr<BoolType>> nonNegs = collectNonNegs(target);
        if (!nonNegs.isEmpty()) {
            regions.add(And(And(nonNegs), rNonNeg));
        }
        return regions;
    }

    private List<Expr<BoolType>> generateScopedRegions(
            final Valuation target, final Expr<IntType> r) {
        final List<Expr<BoolType>> regions = new ArrayList<>();
        final Expr<BoolType> rNonNeg = Geq(r, Int(0));
        final List<Expr<BoolType>> nonNegs = collectNonNegs(target);

        final List<Expr<BoolType>> boolEqs = new ArrayList<>();
        for (VarDecl<BoolType> b : boolVars) {
            final Boolean val = getBoolVal(target, b);
            if (val != null) {
                boolEqs.add(val ? b.getRef() : Not(b.getRef()));
            }
        }
        if (!boolEqs.isEmpty()) {
            regions.add(And(And(boolEqs), rNonNeg));
            if (!nonNegs.isEmpty()) {
                regions.add(And(And(boolEqs), And(nonNegs), rNonNeg));
            }
        }

        // Phase-scoped: fix one integer variable (e.g. phase == 2) without fixing variables in R
        final Set<VarDecl<?>> rVars = ExprUtils.getVars(r);
        for (VarDecl<IntType> phaseVar : intVars) {
            if (rVars.contains(phaseVar)) {
                continue;
            }
            final BigInteger val = getIntVal(target, phaseVar);
            if (val != null) {
                final Expr<BoolType> phaseEq = Eq(phaseVar.getRef(), Int(val));
                regions.add(And(phaseEq, rNonNeg));
                if (!nonNegs.isEmpty()) {
                    regions.add(And(phaseEq, And(nonNegs), rNonNeg));
                }
                if (!boolEqs.isEmpty()) {
                    regions.add(And(phaseEq, And(boolEqs), rNonNeg));
                }
            }
        }
        return regions;
    }

    private List<Expr<BoolType>> collectNonNegs(final Valuation target) {
        final List<Expr<BoolType>> nonNegs = new ArrayList<>();
        for (VarDecl<IntType> v : intVars) {
            final BigInteger val = getIntVal(target, v);
            if (val != null && val.signum() >= 0) {
                nonNegs.add(Geq(v.getRef(), Int(0)));
            }
        }
        return nonNegs;
    }

    private Optional<Valuation> findConcreteSuccessor(
            final Valuation s,
            final Expr<BoolType> trans,
            final Expr<BoolType> c,
            final boolean requireNotQ,
            final Expr<BoolType> q) {
        final Expr<BoolType> cPrime = ExprUtils.applyPrimes(c, VarIndexingFactory.indexing(1));
        Expr<BoolType> query = And(s.toExpr(), trans, Not(cPrime));
        if (requireNotQ) {
            final Expr<BoolType> qPrime = ExprUtils.applyPrimes(q, VarIndexingFactory.indexing(1));
            query = And(query, Not(qPrime));
        }
        sharedSolver.push();
        try {
            sharedSolver.add(PathUtils.unfold(query, 0));
            if (sharedSolver.check().isSat()) {
                final Valuation model = sharedSolver.getModel();
                return Optional.of(
                        PathUtils.extractValuation(
                                model, VarIndexingFactory.indexing(1), stateVars));
            }
            return Optional.empty();
        } finally {
            sharedSolver.pop();
        }
    }

    private boolean isUnsat(final Expr<BoolType> formula) {
        sharedSolver.push();
        try {
            sharedSolver.add(PathUtils.unfold(formula, 0));
            return sharedSolver.check().isUnsat();
        } finally {
            sharedSolver.pop();
        }
    }

    private boolean evalHolds(final Expr<BoolType> expr, final Valuation val) {
        try {
            final LitExpr<BoolType> lit = expr.eval(val);
            return ((BoolLitExpr) lit).getValue();
        } catch (Exception e) {
            return !isUnsat(And(val.toExpr(), expr));
        }
    }

    private boolean isNotQ(final Valuation val, final Expr<BoolType> q) {
        return !evalHolds(q, val);
    }

    @SuppressWarnings("unchecked")
    private <T extends Type> Expr<T> substitutePrimesWithDelta(
            final Expr<T> expr, final Map<VarDecl<IntType>, BigInteger> deltas) {
        if (expr instanceof PrimeExpr<?> prime) {
            final Expr<?> inner = prime.getOp();
            if (inner instanceof hu.bme.mit.theta.core.type.anytype.RefExpr<?> ref) {
                final Decl<?> decl = ref.getDecl();
                if (decl instanceof VarDecl<?> vd) {
                    if (vd.getType() instanceof IntType && deltas.containsKey(vd)) {
                        final BigInteger d = deltas.get(vd);
                        final Expr<IntType> vRef = ((VarDecl<IntType>) vd).getRef();
                        return (Expr<T>) (d.signum() == 0 ? vRef : Add(vRef, Int(d)));
                    }
                    if (vd.getType() instanceof BoolType) {
                        return (Expr<T>) vd.getRef();
                    }
                }
            }
        }
        return expr.map(child -> substitutePrimesWithDelta(child, deltas));
    }

    private SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> checkReachabilityPred(
            final STS sts) {
        if (sts.getInit().equals(False())) {
            return SafetyResult.safe(new InvariantForRlive(False()));
        }
        final StsConfig<? extends State, ? extends Action, ? extends Prec> config =
                new StsConfigBuilder(
                                StsConfigBuilder.Domain.PRED_CART,
                                StsConfigBuilder.Refinement.SEQ_ITP,
                                solverFactory)
                        .build(sts);
        final TempChecker<P, InvariantForRlive, Trace<Valuation, StsAction>> checker =
                new TempChecker<>();
        checker.setConfig(config, sts);
        return checker.check();
    }

    /**
     * Produces a complete concrete valuation for ALL {@code stateVars} at the end of a genuine
     * reachable prefix of length {@code steps}, avoiding partial valuations from predicate CEGAR.
     */
    private Optional<Valuation> concretizeReachableBadState(
            final Expr<BoolType> init,
            final Expr<BoolType> trans,
            final Expr<BoolType> q,
            final Expr<BoolType> c,
            final int steps) {
        sharedSolver.push();
        try {
            sharedSolver.add(PathUtils.unfold(And(init, Not(c)), 0));
            for (int i = 0; i < steps; i++) {
                sharedSolver.add(PathUtils.unfold(trans, i));
                sharedSolver.add(PathUtils.unfold(Not(c), i + 1));
            }
            sharedSolver.add(PathUtils.unfold(Not(q), steps));
            if (sharedSolver.check().isSat()) {
                final Valuation model = sharedSolver.getModel();
                return Optional.of(
                        PathUtils.extractValuation(
                                model, VarIndexingFactory.indexing(steps), stateVars));
            }
            return Optional.empty();
        } finally {
            sharedSolver.pop();
        }
    }

    private Valuation projectToStateVars(final Valuation val) {
        final Set<Decl<?>> varSet = new HashSet<>(stateVars);
        final Map<Decl<?>, LitExpr<?>> map = new HashMap<>();
        for (Map.Entry<Decl<?>, LitExpr<?>> e : val.toMap().entrySet()) {
            if (varSet.contains(e.getKey())) {
                map.put(e.getKey(), e.getValue());
            }
        }
        return ImmutableValuation.from(map);
    }

    private static BigInteger getIntVal(final Valuation val, final VarDecl<IntType> v) {
        final Optional<LitExpr<IntType>> lit = val.eval(v);
        return lit.map(l -> ((IntLitExpr) l).getValue()).orElse(null);
    }

    private static Boolean getBoolVal(final Valuation val, final VarDecl<BoolType> b) {
        final Optional<LitExpr<BoolType>> lit = val.eval(b);
        return lit.map(l -> ((BoolLitExpr) l).getValue()).orElse(null);
    }

    private static List<BigInteger> extractIntConstants(final MonolithicExpr mono) {
        final Set<BigInteger> set = new LinkedHashSet<>();
        collectInts(mono.getTransExpr(), set);
        collectInts(mono.getPropExpr(), set);
        collectInts(mono.getInitExpr(), set);
        return new ArrayList<>(set);
    }

    private static void collectInts(final Expr<?> expr, final Set<BigInteger> out) {
        if (expr instanceof IntLitExpr lit) {
            out.add(lit.getValue());
        } else {
            for (Expr<?> op : expr.getOps()) {
                collectInts(op, out);
            }
        }
    }
}
