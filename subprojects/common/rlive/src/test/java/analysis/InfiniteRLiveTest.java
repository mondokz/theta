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
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And;
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.*;

import hu.bme.mit.theta.analysis.expl.ExplPrec;
import hu.bme.mit.theta.common.logging.ConsoleLogger;
import hu.bme.mit.theta.common.logging.Logger;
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
 * Tests {@link InfiniteRLiveChecker} on infinite-state integer transition systems where
 * finite-state {@link RLiveChecker} would diverge enumerating unbounded states.
 */
public class InfiniteRLiveTest {

    private InfiniteRLiveChecker<ExplPrec> createChecker(final STS sts) {
        return new InfiniteRLiveChecker<>(
                new StsToMonolithicAdapter(sts).getMonolithicExpr(),
                Z3LegacySolverFactory.getInstance(),
                new ConsoleLogger(Logger.Level.SUBSTEP));
    }

    @Test
    @DisplayName("Infinite-state countdown from arbitrary x >= 0 to 0 [SAFE]")
    public void testUnboundedCountdownSafe() {
        final VarDecl<IntType> xVar = Var("x", Int());
        final var x = xVar.getRef();
        final var xP = Prime(x);

        final Expr<BoolType> init = Geq(x, Int(0));
        final Expr<BoolType> trans =
                Or(
                        And(Gt(x, Int(0)), Eq(xP, Sub(x, Int(1)))),
                        And(Eq(x, Int(0)), Eq(xP, Int(0))));
        final Expr<BoolType> badEvent = Gt(x, Int(0));

        final var checker = createChecker(new STS(init, trans, badEvent));
        final var result = checker.check();
        Assertions.assertTrue(result.isSafe(), "Expected SAFE, log=" + checker.getDiscoveredProofLog());
    }

    @Test
    @DisplayName("Infinite-state count-up from arbitrary x <= 100 to 100 [SAFE]")
    public void testUnboundedCountUpSafe() {
        final VarDecl<IntType> xVar = Var("x", Int());
        final var x = xVar.getRef();
        final var xP = Prime(x);

        final Expr<BoolType> init = Leq(x, Int(100));
        final Expr<BoolType> trans =
                Or(
                        And(Lt(x, Int(100)), Eq(xP, Add(x, Int(1)))),
                        And(Geq(x, Int(100)), Eq(xP, x)));
        final Expr<BoolType> badEvent = Lt(x, Int(100));

        final var checker = createChecker(new STS(init, trans, badEvent));
        final var result = checker.check();
        Assertions.assertTrue(result.isSafe(), "Expected SAFE, log=" + checker.getDiscoveredProofLog());
    }

    @Test
    @DisplayName("Infinite-state 2-variable nondeterministic countdown (R = x + y) [SAFE]")
    public void testTwoVarSumCountdownSafe() {
        final VarDecl<IntType> xVar = Var("x", Int());
        final VarDecl<IntType> yVar = Var("y", Int());
        final var x = xVar.getRef();
        final var y = yVar.getRef();
        final var xP = Prime(x);
        final var yP = Prime(y);

        final Expr<BoolType> init = And(Geq(x, Int(0)), Geq(y, Int(0)));
        final Expr<BoolType> trans =
                Or(
                        And(Gt(x, Int(0)), Eq(xP, Sub(x, Int(1))), Eq(yP, y)),
                        And(Gt(y, Int(0)), Eq(yP, Sub(y, Int(1))), Eq(xP, x)),
                        And(Eq(x, Int(0)), Eq(y, Int(0)), Eq(xP, Int(0)), Eq(yP, Int(0))));
        final Expr<BoolType> badEvent = Or(Gt(x, Int(0)), Gt(y, Int(0)));

        final var checker = createChecker(new STS(init, trans, badEvent));
        final var result = checker.check();
        Assertions.assertTrue(result.isSafe(), "Expected SAFE, log=" + checker.getDiscoveredProofLog());
    }

    @Test
    @DisplayName("Infinite-state 2-phase layered shoals (phase 1: y -> 0, phase 2: x -> 0) [SAFE]")
    public void testTwoPhaseLayeredShoalsSafe() {
        final VarDecl<IntType> phaseVar = Var("phase", Int());
        final VarDecl<IntType> xVar = Var("x", Int());
        final VarDecl<IntType> yVar = Var("y", Int());
        final var p = phaseVar.getRef();
        final var x = xVar.getRef();
        final var y = yVar.getRef();
        final var pP = Prime(p);
        final var xP = Prime(x);
        final var yP = Prime(y);

        final Expr<BoolType> init = And(Eq(p, Int(1)), Geq(x, Int(0)), Geq(y, Int(0)));
        final Expr<BoolType> trans =
                Or(
                        // Phase 1: decrement y until 0, then move to phase 2
                        And(Eq(p, Int(1)), Gt(y, Int(0)), Eq(pP, Int(1)), Eq(xP, x), Eq(yP, Sub(y, Int(1)))),
                        And(Eq(p, Int(1)), Eq(y, Int(0)), Eq(pP, Int(2)), Eq(xP, x), Eq(yP, Int(0))),
                        // Phase 2: decrement x until 0, then move to phase 0 (done)
                        And(Eq(p, Int(2)), Gt(x, Int(0)), Eq(pP, Int(2)), Eq(xP, Sub(x, Int(1))), Eq(yP, y)),
                        And(Eq(p, Int(2)), Eq(x, Int(0)), Eq(pP, Int(0)), Eq(xP, Int(0)), Eq(yP, Int(0))),
                        // Phase 0: done forever
                        And(Eq(p, Int(0)), Eq(pP, Int(0)), Eq(xP, Int(0)), Eq(yP, Int(0))));
        final Expr<BoolType> badEvent = Neq(p, Int(0));

        final var checker = createChecker(new STS(init, trans, badEvent));
        final var result = checker.check();
        Assertions.assertTrue(result.isSafe(), "Expected SAFE, log=" + checker.getDiscoveredProofLog());
    }

    @Test
    @DisplayName("Infinite-state unbounded divergence (x' = x + 1, no finite lasso) [UNSAFE]")
    public void testUnboundedDivergenceUnsafe() {
        final VarDecl<IntType> xVar = Var("x", Int());
        final var x = xVar.getRef();
        final var xP = Prime(x);

        final Expr<BoolType> init = Geq(x, Int(0));
        final Expr<BoolType> trans = Eq(xP, Add(x, Int(1)));
        final Expr<BoolType> badEvent = Gt(x, Int(0));

        final var checker = createChecker(new STS(init, trans, badEvent));
        final var result = checker.check();
        Assertions.assertTrue(result.isUnsafe(), "Expected UNSAFE, log=" + checker.getDiscoveredProofLog());
    }

    @Test
    @DisplayName("Infinite-state countdown that can stall (x' = x) [UNSAFE]")
    public void testStallingCountdownUnsafe() {
        final VarDecl<IntType> xVar = Var("x", Int());
        final var x = xVar.getRef();
        final var xP = Prime(x);

        final Expr<BoolType> init = Geq(x, Int(0));
        final Expr<BoolType> trans =
                Or(
                        And(Gt(x, Int(0)), Or(Eq(xP, Sub(x, Int(1))), Eq(xP, x))),
                        And(Eq(x, Int(0)), Eq(xP, Int(0))));
        final Expr<BoolType> badEvent = Gt(x, Int(0));

        final var checker = createChecker(new STS(init, trans, badEvent));
        final var result = checker.check();
        Assertions.assertTrue(result.isUnsafe(), "Expected UNSAFE, log=" + checker.getDiscoveredProofLog());
    }
}
