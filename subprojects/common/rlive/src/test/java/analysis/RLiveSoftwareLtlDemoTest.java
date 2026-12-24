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

import static hu.bme.mit.theta.core.decl.Decls.Var;
import static hu.bme.mit.theta.core.type.anytype.Exprs.Prime;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.*;
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And;
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.*;

import hu.bme.mit.theta.analysis.expl.ExplPrec;
import hu.bme.mit.theta.common.logging.NullLogger;
import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.solver.z3legacy.Z3LegacySolverFactory;
import hu.bme.mit.theta.sts.STS;
import hu.bme.mit.theta.sts.analysis.StsToMonolithicAdapter;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.DisplayName;
import org.junit.jupiter.api.Test;

/**
 * Demonstrates verifying software & LTL liveness properties using {@link RLiveChecker} and {@link
 * KFairChecker}. Each STS uses the Büchi convention: {@code sts.getProp()} is the bad / accepting
 * event {@code b}, and the checker proves {@code FG (!b)} (Safe) or finds a lasso visiting {@code
 * b} infinitely often (Unsafe).
 */
public class RLiveSoftwareLtlDemoTest {

    private void verifyAllCheckers(
            final STS sts, final boolean expectedSafe, final boolean pureBoolean) throws Exception {
        final var solverFactory = Z3LegacySolverFactory.getInstance();
        final var logger = NullLogger.getInstance();
        final var mono = new StsToMonolithicAdapter(sts).getMonolithicExpr();

        final var rliveCegar =
                new RLiveChecker<ExplPrec>(
                        mono, new TempChecker<>(), true, false, solverFactory, logger);
        Assertions.assertEquals(expectedSafe, rliveCegar.check().isSafe(), "RLive (CEGAR)");

        if (pureBoolean) {
            final var rliveIc3 =
                    new RLiveChecker<ExplPrec>(
                            mono, new TempChecker<>(), true, true, solverFactory, logger);
            Assertions.assertEquals(expectedSafe, rliveIc3.check().isSafe(), "RLive (IC3)");

            final var kFair =
                    new KFairChecker<ExplPrec>(
                            sts, new TempChecker<>(), solverFactory, KFairChecker.Mode.K_FAIR, logger);
            Assertions.assertEquals(expectedSafe, kFair.check().isSafe(), "KFair");
        } else {
            final var infRlive =
                    new InfiniteRLiveChecker<ExplPrec>(mono, solverFactory, logger);
            Assertions.assertEquals(expectedSafe, infRlive.check().isSafe(), "InfiniteRLive");
        }
    }

    /**
     * Builds a server fault-recovery model:
     * {@code mode}: 0 = OK, 1 = FAULT, 2 = RECOVERING.
     * LTL property: {@code FG (mode == 0)} (bad event {@code b}: {@code mode != 0}).
     */
    private STS buildFaultRecoverySts(final boolean boundedRetries) {
        final VarDecl<IntType> mode = Var("mode", Int());
        final VarDecl<IntType> retries = Var("retries", Int());
        final var m = mode.getRef();
        final var r = retries.getRef();
        final var mP = Prime(m);
        final var rP = Prime(r);

        // Start in FAULT with 0 retries used
        final Expr<BoolType> init = And(Eq(m, Int(1)), Eq(r, Int(0)));

        // Transitions:
        // FAULT (1) -> RECOVERING (2), retries unchanged
        final Expr<BoolType> tFaultToRec =
                And(Eq(m, Int(1)), Eq(mP, Int(2)), Eq(rP, r));

        // RECOVERING (2) -> either succeeds to OK (0), or retries again
        final Expr<BoolType> tRecSucceed =
                And(Eq(m, Int(2)), Eq(mP, Int(0)), Eq(rP, r));
        final Expr<BoolType> tRecRetry =
                boundedRetries
                        // Safe: at most 2 retries allowed before forced recovery
                        ? And(Eq(m, Int(2)), Lt(r, Int(2)), Eq(mP, Int(1)), Eq(rP, Add(r, Int(1))))
                        // Unsafe: retry counter can reset / loop forever
                        : And(Eq(m, Int(2)), Eq(mP, Int(1)), Eq(rP, r));

        // OK (0) stays OK (0)
        final Expr<BoolType> tStayOk =
                And(Eq(m, Int(0)), Eq(mP, Int(0)), Eq(rP, r));

        final Expr<BoolType> trans = Or(tFaultToRec, tRecSucceed, tRecRetry, tStayOk);
        final Expr<BoolType> badEvent = Neq(m, Int(0));
        return new STS(init, trans, badEvent);
    }

    @Test
    @DisplayName("Software Recovery: bounded retries guarantee FG (mode == OK) [SAFE]")
    public void testFaultRecoverySafe() throws Exception {
        verifyAllCheckers(buildFaultRecoverySts(true), true, false);
    }

    @Test
    @DisplayName("Software Recovery: unbounded retry loop violates FG (mode == OK) [UNSAFE]")
    public void testFaultRecoveryUnsafe() throws Exception {
        verifyAllCheckers(buildFaultRecoverySts(false), false, false);
    }

    /**
     * Builds a 2-process mutual exclusion arbiter composed with a Büchi monitor for the LTL
     * response property {@code G(req1 -> F grant1)} (no starvation for process 1).
     * Monitor uses two booleans ({@code starving}, {@code done}): initially both false; on
     * {@code req1 && !grant1} it may enter {@code starving}; it stays {@code starving} while
     * {@code !grant1} and moves permanently to {@code done} once {@code grant1} occurs.
     * Bad event {@code b}: {@code starving}.
     */
    private STS buildArbiterStarvationSts(final boolean fairRoundRobin) {
        final VarDecl<BoolType> turn = Var("turn", Bool());
        final VarDecl<BoolType> req0 = Var("req0", Bool());
        final VarDecl<BoolType> req1 = Var("req1", Bool());
        final VarDecl<BoolType> starving = Var("starving", Bool());
        final VarDecl<BoolType> done = Var("done", Bool());

        final var t = turn.getRef();
        final var r0 = req0.getRef();
        final var r1 = req1.getRef();
        final var st = starving.getRef();
        final var dn = done.getRef();

        final var tP = Prime(t);
        final var r0P = Prime(r0);
        final var r1P = Prime(r1);
        final var stP = Prime(st);
        final var dnP = Prime(dn);

        final Expr<BoolType> init = And(Not(t), Not(st), Not(dn));

        // Combinational grant logic for current step (mutual exclusion: never both granted)
        final Expr<BoolType> g0 =
                fairRoundRobin ? And(r0, Or(Not(r1), Not(t))) : r0;
        final Expr<BoolType> g1 =
                fairRoundRobin ? And(r1, Or(Not(r0), t)) : And(r1, Not(r0));

        // Fair arbiter flips turn on grant; unfair arbiter keeps turn fixed
        final Expr<BoolType> turnLogic =
                fairRoundRobin
                        ? Iff(tP, Or(g0, And(Not(g1), t)))
                        : Iff(tP, t);

        // Sticky requests: once requested, a process keeps requesting until granted
        final Expr<BoolType> reqLogic =
                And(
                        Imply(And(r0, Not(g0)), r0P),
                        Imply(And(r1, Not(g1)), r1P));

        // Büchi monitor for !(G(req1 -> F grant1)) == F(req1 & G !grant1)
        final Expr<BoolType> monLogic =
                Or(
                        And(Not(st), Not(dn), Not(stP), Not(dnP)),
                        And(Not(st), Not(dn), And(r1, Not(g1)), stP, Not(dnP)),
                        And(st, Not(dn), Not(g1), stP, Not(dnP)),
                        And(st, Not(dn), g1, Not(stP), dnP),
                        And(dn, Not(stP), dnP));

        final Expr<BoolType> trans = And(turnLogic, reqLogic, monLogic);
        final Expr<BoolType> badEvent = st;
        return new STS(init, trans, badEvent);
    }

    @Test
    @DisplayName("LTL G(req1 -> F grant1): fair round-robin arbiter is starvation-free [SAFE]")
    public void testArbiterStarvationFreeSafe() throws Exception {
        verifyAllCheckers(buildArbiterStarvationSts(true), true, true);
    }

    @Test
    @DisplayName("LTL G(req1 -> F grant1): strict-priority arbiter starves proc 1 [UNSAFE]")
    public void testArbiterStarvationUnsafe() throws Exception {
        verifyAllCheckers(buildArbiterStarvationSts(false), false, true);
    }

    /**
     * Builds a producer-consumer task queue with a fairness assumption:
     * LTL: {@code GF workerRuns -> G(pending -> F done)}.
     * Degeneralized with 1-bit fairness tracker {@code seenWorker} so a bad lasso must
     * BOTH stay {@code pending} AND visit {@code workerRuns} infinitely often.
     */
    private STS buildFairResponseSts(final boolean workerClearsTask) {
        final VarDecl<BoolType> pending = Var("pending", Bool());
        final VarDecl<BoolType> workerRuns = Var("workerRuns", Bool());
        final VarDecl<BoolType> tracking = Var("tracking", Bool());
        final VarDecl<BoolType> seenWorker = Var("seenWorker", Bool());

        final var p = pending.getRef();
        final var w = workerRuns.getRef();
        final var tr = tracking.getRef();
        final var sw = seenWorker.getRef();

        final var pP = Prime(p);
        final var wP = Prime(w);
        final var trP = Prime(tr);
        final var swP = Prime(sw);

        final Expr<BoolType> init = And(p, Not(tr), Not(sw));

        // System dynamics: workerRuns is nondeterministic; when it runs, does it clear pending?
        final Expr<BoolType> sysTrans =
                workerClearsTask
                        // Safe: whenever worker runs, pending becomes false
                        ? Iff(pP, And(p, Not(w)))
                        // Unsafe: worker can run without clearing pending
                        : Imply(p, pP);

        // Monitor + degeneralized fairness:
        // tracking guesses pending will never clear; seenWorker flips true when workerRuns
        // while tracking & pending, then resets to pulse the bad event infinitely often.
        final Expr<BoolType> monTrans =
                And(
                        Or(And(Not(tr), Not(trP)), And(Not(tr), p, trP), And(tr, p, trP)),
                        Iff(swP, And(trP, pP, wP, Not(sw))));

        // Bad event pulses whenever tracking && pending && seenWorker (needs GF workerRuns & G pending)
        final Expr<BoolType> badEvent = And(tr, p, sw);
        return new STS(init, And(sysTrans, monTrans), badEvent);
    }

    @Test
    @DisplayName("Fair LTL (GF workerRuns -> F !pending): clearing worker satisfies liveness [SAFE]")
    public void testFairResponseSafe() throws Exception {
        verifyAllCheckers(buildFairResponseSts(true), true, true);
    }

    @Test
    @DisplayName("Fair LTL (GF workerRuns -> F !pending): buggy worker violates liveness [UNSAFE]")
    public void testFairResponseUnsafe() throws Exception {
        verifyAllCheckers(buildFairResponseSts(false), false, true);
    }
}
