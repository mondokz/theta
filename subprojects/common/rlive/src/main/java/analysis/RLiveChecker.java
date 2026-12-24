/*
 *  Copyright 2025 Budapest University of Technology and Economics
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

import hu.bme.mit.theta.analysis.*;
import hu.bme.mit.theta.analysis.algorithm.Proof;
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker;
import hu.bme.mit.theta.analysis.algorithm.SafetyResult;
import hu.bme.mit.theta.analysis.algorithm.bounded.MonolithicExpr;
import hu.bme.mit.theta.analysis.algorithm.ic3.Ic3Checker;
import hu.bme.mit.theta.analysis.expl.ExplState;
import hu.bme.mit.theta.analysis.expr.ExprAction;
import hu.bme.mit.theta.analysis.pred.PredState;
import hu.bme.mit.theta.analysis.unit.UnitPrec;
import hu.bme.mit.theta.common.logging.Logger;
import hu.bme.mit.theta.common.logging.NullLogger;
import hu.bme.mit.theta.core.decl.Decl;
import hu.bme.mit.theta.core.decl.Decls;
import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.model.ImmutableValuation;
import hu.bme.mit.theta.core.model.Valuation;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.LitExpr;
import hu.bme.mit.theta.core.type.anytype.PrimeExpr;
import hu.bme.mit.theta.core.type.anytype.RefExpr;
import hu.bme.mit.theta.core.type.booltype.AndExpr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.utils.ExprUtils;
import hu.bme.mit.theta.core.utils.PathUtils;
import hu.bme.mit.theta.core.utils.indexings.VarIndexingFactory;
import hu.bme.mit.theta.solver.SolverFactory;
import hu.bme.mit.theta.solver.UCSolver;
import hu.bme.mit.theta.sts.STS;
import hu.bme.mit.theta.sts.analysis.StsAction;
import hu.bme.mit.theta.sts.analysis.config.StsConfig;
import hu.bme.mit.theta.sts.analysis.config.StsConfigBuilder;

import java.util.*;
import java.util.stream.Collectors;

import static hu.bme.mit.theta.core.type.booltype.BoolExprs.False;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.True;
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.*;

public class RLiveChecker<P extends Prec> implements SafetyChecker<Proof, Cex, P> {
    private final TempChecker<P, InvariantForRlive, Trace<Valuation, StsAction>> baseChecker;
    private final MonolithicExpr monolithicExpr;
    private final List<VarDecl<?>> stateVars;
    private final Set<Decl<?>> stateVarSet;
    private final List<Expr<BoolType>> shoals = new ArrayList<>();
    private final Set<Expr<BoolType>> shoalSet = new HashSet<>();
    final boolean pruneEnabled;
    private UCSolver ucSolver;
    private final Logger logger;
    private final Logger.Level level = Logger.Level.SUBSTEP;
    private boolean useIC3checker;
    private SolverFactory solverFactory;

    public RLiveChecker(
            final MonolithicExpr monolithicExpr,
            final TempChecker<P, InvariantForRlive, Trace<Valuation, StsAction>> baseChecker,
            final boolean pruneEnabled,
            final boolean useIC3,
            final SolverFactory solverFactory,
            final Logger logger) {
        this.pruneEnabled = pruneEnabled;
        this.monolithicExpr = new MonolithicExpr(monolithicExpr.getInitExpr(), monolithicExpr.getTransExpr(), Not(monolithicExpr.getPropExpr()));
        this.stateVars = computeStateVars(this.monolithicExpr.getVars());
        this.stateVarSet = new HashSet<>(this.stateVars);
        this.baseChecker = Objects.requireNonNull(baseChecker);

        this.logger = logger;
        this.useIC3checker = useIC3;
        this.solverFactory = solverFactory;
    }

    private static List<VarDecl<?>> computeStateVars(final List<VarDecl<?>> allVars) {
        // For AIGER-derived STSs, project state onto latches and degeneralization bits only
        // so combinational AND gates and primary inputs do not bloat IC3/visited/shoals.
        final boolean isAiger = allVars.stream().anyMatch(v -> v.getName().startsWith("LATCH"));
        if (!isAiger) {
            return List.copyOf(allVars);
        }
        final List<VarDecl<?>> latches = allVars.stream()
                .filter(v -> !v.getName().startsWith("AND")
                        && !v.getName().startsWith("IN")
                        && !v.getName().equals("FALSE"))
                .toList();
        return latches.isEmpty() ? List.copyOf(allVars) : latches;
    }

    private Expr<BoolType> currentShoal() {
        return shoals.isEmpty() ? False() : Or(shoals);
    }

    private void addShoal(final Expr<BoolType> expr) {
        if (expr != null && !expr.equals(False()) && shoalSet.add(expr)) {
            shoals.add(expr);
            if (ucSolver != null) {
                var dPrime = ExprUtils.applyPrimes(expr, VarIndexingFactory.indexing(1));
                ucSolver.track(PathUtils.unfold(Not(dPrime), 0));
            }
        }
    }

    @Override
    public SafetyResult<Proof, Cex> check(final P input) {
        shoals.clear();
        shoalSet.clear();
        System.out.println("rlive started");
        logger.write(level, "r-live started with: ");
        logger.write(level, pruneEnabled ? "pruning enabled \n" : "pruning disabled \n");
        try (final UCSolver solver = solverFactory.createUCSolver()) {
            this.ucSolver = solver;
            this.ucSolver.track(PathUtils.unfold(monolithicExpr.getTransExpr(), 0));
            while (true) {

                var sts = prepareInitialQuery(monolithicExpr.getTransExpr(), monolithicExpr.getPropExpr(), monolithicExpr.getInitExpr());
                SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> result = checkReachability(sts);

                if (result.isUnsafe()) {
                    List<Trace<Valuation, StsAction>> traceList = new ArrayList<>();
                    traceList.add(getTrace(result));
                    Valuation s = extractReachedNotQState(result);
                    Map<Valuation, Integer> visited = new HashMap<>();
                    var cex = searchCex(s, visited, traceList);

                    if (cex != null) {
                        List<ExplState> states = new ArrayList<>(cex.stream().flatMap(trace -> trace.getStates().stream()).map(ExplState::of).toList());
                        states.add(0, ExplState.of(ImmutableValuation.from(Collections.emptyMap())));
                        List<StsAction> actions = Collections.nCopies(states.size() - 1, StsAction.of(new STS(monolithicExpr.getInitExpr(), monolithicExpr.getTransExpr(), monolithicExpr.getPropExpr())));
                        return SafetyResult.unsafe(Trace.of(states, actions), result.asUnsafe().getProof());
                    }
                } else {
                    logger.write(level,"CANT find new bad state from start");
                    return SafetyResult.safe(result.asSafe().getProof());
                }

            }
        } catch (Exception e) {
            throw new RuntimeException(e);
        } finally {
            this.ucSolver = null;
        }
    }

    private List<Trace<Valuation, StsAction>> searchCex(final Valuation s, Map<Valuation, Integer> visited, List<Trace<Valuation, StsAction>> traceList) {
        int stateId;
        if (visited.containsKey(s)) {
            logger.write(level,"REVISITED bad state #%d ", visited.get(s));
            return traceList;
        } else {
            stateId = visited.size() + 1;
            if (stateId == 1){
                logger.write(level,"NEW bad state found from INIT: #%d%n", visited.size() + 1);
                visited.put(s, visited.size() + 1);
            } else {
                logger.write(level,"NEW bad state found: #%d%n", visited.size() + 1);
                visited.put(s, visited.size() + 1);
            }

        }
        while (true) {

            if (pruneEnabled) {
                logger.write(level,"prune starting \n");
                boolean result = false;
                try {
                    result = pruneDead(s);
                } catch (Exception e) {
                    System.out.println(e.getMessage());
                }
                logger.write(level,"prune finished with result: %b \n", result);
                if (result) {
                    return null;
                }
            }

            var sts = prepareStepQuery(monolithicExpr.getTransExpr(), monolithicExpr.getPropExpr(), s);
            logger.write(level,"searching new bad state from #%d \n", stateId);
            SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> result = checkReachability(sts);
            logger.write(level,"search finished: ");


            if (result.isUnsafe()) {
                Valuation t = extractReachedNotQState(result);
                List<Trace<Valuation, StsAction>> newTraceList = new ArrayList<>(traceList);
                newTraceList.add(getTrace(result));
                var cex = searchCex(t, visited, newTraceList);
                if (cex != null) {
                    return cex;
                }
            } else {
                var invariant = result.getProof();
                addShoal(invariant.getInvariant());
                addShoal(And(s.toExpr(), Not(monolithicExpr.getPropExpr())));
                logger.write(level,"backtrack from shoal \n");
                return null;
            }
        }
    }

    private Trace<Valuation, StsAction> getTrace(SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> result) {
        List<Valuation> valuationList = new ArrayList<>();
        result.asUnsafe().getCex().getStates().forEach(val -> {

            Map<Decl<?>, LitExpr<?>> x = val.toMap().entrySet().stream()
                    .filter(entry -> !entry.getKey().getName().contains("_temp"))
                    .collect(Collectors.toMap(Map.Entry::getKey, Map.Entry::getValue));
            valuationList.add(ImmutableValuation.from(x));
        });
        var actionList = result.asUnsafe().getCex().getActions().stream().map(x -> StsAction.of(new STS(monolithicExpr.getInitExpr(), monolithicExpr.getTransExpr(), monolithicExpr.getPropExpr()))).toList();
        return Trace.of(valuationList, actionList);
    }

    private static List<Expr<BoolType>> unfoldConjuncts(final Valuation val) {
        final Expr<BoolType> unfolded = PathUtils.unfold(val.toExpr(), 0);
        if (unfolded instanceof AndExpr andExpr) {
            return new ArrayList<>(andExpr.getOps());
        }
        return List.of(unfolded);
    }

    private boolean pruneDead(final Valuation s) {
        final List<Expr<BoolType>> sLits = unfoldConjuncts(s);
        final Set<Expr<BoolType>> sLitSet = new HashSet<>(sLits);
        while (true) {
            ucSolver.push();
            ucSolver.track(sLits);
            var status = ucSolver.check();
            if (status.isSat()) {
                var model = ucSolver.getModel();
                var succVal = PathUtils.extractValuation(model, VarIndexingFactory.indexing(1), stateVars);
                ucSolver.pop();
                final List<Expr<BoolType>> lLits = unfoldConjuncts(succVal);
                final Set<Expr<BoolType>> lLitSet = new HashSet<>(lLits);
                ucSolver.push();
                ucSolver.track(lLits);
                var status2 = ucSolver.check();
                if (status2.isUnsat()) {
                    var uc = new ArrayList<>(ucSolver.getUnsatCore());
                    uc.retainAll(lLitSet);
                    ucSolver.pop();
                    addShoal(uc.isEmpty() ? succVal.toExpr() : PathUtils.foldin(And(uc), 0));
                } else {
                    ucSolver.pop();
                    return false;
                }
            } else if (status.isUnsat()) {
                var uc = new ArrayList<>(ucSolver.getUnsatCore());
                uc.retainAll(sLitSet);
                ucSolver.pop();
                addShoal(uc.isEmpty() ? s.toExpr() : PathUtils.foldin(And(uc), 0));
                return true;
            }
        }
    }

    private STS prepareInitialQuery(Expr<BoolType> t, Expr<BoolType> q, Expr<BoolType> i) {
        var c = currentShoal();
        var cPrime = ExprUtils.applyPrimes(c, VarIndexingFactory.indexing(1));
        var initExpr = And(i, Not(c));
        var transExpr = And(t, Not(c), Not(cPrime));
        var propExpr = Or(q, c);
        return new STS(initExpr, transExpr, propExpr);
    }

    private STS prepareStepQuery(Expr<BoolType> t, Expr<BoolType> q, Valuation s) {
        var c = currentShoal();
        var cPrime = ExprUtils.applyPrimes(c, VarIndexingFactory.indexing(1));
        var transExpr = And(t, Not(c), Not(cPrime));
        var propExpr = Or(q, c);

        // Enforce Not(q) on the predecessor state s so input-dependent acceptance
        // literals cannot be bypassed when leaving s.
        var simplified = ExprUtils.simplify(And(Not(q), t), s);
        Map<Decl<?>, VarDecl<?>> tempVars = new HashMap<>();
        var nextFromS = unprimeAndRenameUnbound(simplified, tempVars);
        var initExpr = And(nextFromS, Not(c));
        return new STS(initExpr, transExpr, propExpr);
    }

    @SuppressWarnings("unchecked")
    private <T extends hu.bme.mit.theta.core.type.Type> Expr<T> unprimeAndRenameUnbound(
            Expr<T> expr, Map<Decl<?>, VarDecl<?>> tempVars) {
        if (expr instanceof PrimeExpr<?> prime) {
            return (Expr<T>) prime.getOp();
        }
        if (expr instanceof RefExpr<?> ref) {
            VarDecl<?> tmp = tempVars.computeIfAbsent(
                    ref.getDecl(),
                    d -> Decls.Var(d.getName() + "_temp", d.getType()));
            return (Expr<T>) tmp.getRef();
        }
        return expr.map(child -> unprimeAndRenameUnbound(child, tempVars));
    }

    private Valuation extractReachedNotQState(SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> result) {
        Trace<Valuation, StsAction> trace =  result.asUnsafe().getCex();
        Valuation val = trace.getStates().get(trace.getStates().size() - 1);

        Map<Decl<?>,LitExpr<?>> filteredMap = val.toMap().entrySet().stream()
                .filter(entry -> stateVarSet.contains(entry.getKey()))
                .collect(Collectors.toMap(Map.Entry::getKey, Map.Entry::getValue));
        return ImmutableValuation.from(filteredMap);
    }

    private SafetyResult<InvariantForRlive, Trace<Valuation, StsAction>> checkReachability(STS sts) {
        if (sts.getInit().equals(False())) {
            return SafetyResult.safe(new InvariantForRlive(False()));
        }
        if (useIC3checker) {
            final MonolithicExpr queryExpr = new MonolithicExpr(
                    sts.getInit(),
                    sts.getTrans(),
                    sts.getProp(),
                    VarIndexingFactory.indexing(1),
                    stateVars);
            try (final Ic3Checker ic3 = new Ic3Checker(
                    queryExpr,
                    solverFactory,
                    true,
                    true,
                    true,
                    true,
                    false,
                    true,
                    NullLogger.getInstance())) {
                final SafetyResult<PredState, Trace<ExplState, ExprAction>> res = ic3.check(UnitPrec.getInstance());
                if (res.isSafe()) {
                    return SafetyResult.safe(new InvariantForRlive(res.asSafe().getProof().toExpr()));
                } else {
                    final List<Valuation> vals = res.asUnsafe().getCex().getStates().stream()
                            .map(ExplState::getVal)
                            .toList();
                    final List<StsAction> actions = Collections.nCopies(Math.max(0, vals.size() - 1), StsAction.of(sts));
                    return SafetyResult.unsafe(Trace.of(vals, actions), new InvariantForRlive(True()));
                }
            } catch (Exception e) {
                throw new RuntimeException(e);
            }
        }
        StsConfig<? extends State, ? extends Action, ? extends Prec> config =
                new StsConfigBuilder(StsConfigBuilder.Domain.EXPL, StsConfigBuilder.Refinement.FW_BIN_ITP, solverFactory)
                        .build(sts);

        baseChecker.setConfig(config,sts);
        var result =  baseChecker.check();
        return result;
    }

}
