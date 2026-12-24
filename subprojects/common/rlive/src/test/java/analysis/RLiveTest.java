package analysis;/*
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

import static hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Neq;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.True;
import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static hu.bme.mit.theta.sts.analysis.config.StsConfigBuilder.Domain.*;
import static hu.bme.mit.theta.sts.analysis.config.StsConfigBuilder.Refinement.SEQ_ITP;

import hu.bme.mit.theta.analysis.expl.ExplPrec;
import hu.bme.mit.theta.cfa.CFA;
import hu.bme.mit.theta.cfa.analysis.CfaToMonolithicAdapter;
import hu.bme.mit.theta.cfa.dsl.CfaDslManager;
import hu.bme.mit.theta.common.Utils;
import hu.bme.mit.theta.common.logging.ConsoleLogger;
import hu.bme.mit.theta.common.logging.Logger;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.solver.z3legacy.Z3LegacySolverFactory;
import hu.bme.mit.theta.sts.STS;
import hu.bme.mit.theta.sts.analysis.StsToMonolithicAdapter;
import hu.bme.mit.theta.sts.analysis.config.StsConfigBuilder;
import hu.bme.mit.theta.sts.dsl.StsDslManager;
import hu.bme.mit.theta.sts.dsl.StsSpec;
import java.io.FileInputStream;
import java.util.Arrays;
import java.util.Collection;
import java.util.List;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.MethodSource;

public class RLiveTest {

    public String filePath;

    public StsConfigBuilder.Domain domain;

    public StsConfigBuilder.Refinement refinement;

    public boolean isSafe;

    public List<Integer> acceptingStateIds;

    public static Collection<Object[]> data() {
        return Arrays.asList(
                new Object[][] {
                        // CFA Edge Case Tests - Simple, debuggable liveness checking scenarios
                        {"src/test/resources/test1.cfa", PRED_CART, SEQ_ITP, false, List.of(2,8)},
                        {"src/test/resources/test2.cfa", PRED_CART, SEQ_ITP, true, List.of(2,4)},
                        {"src/test/resources/test3.cfa", PRED_CART, SEQ_ITP, false, List.of(2,4,8)},
//                        {"""
//                            ; Counter system specification
//                            (declare-const x Int)
//                            (declare-const x.next Int)
//                            (define-fun sv.x () Int (! x :next x.next))
//                            (define-fun init () Bool (! (= x 0) :init true))
//                            (define-fun trans () Bool
//                               (! (or (and (< x 10) (or (= x.next (+ x 1)) (= x.next 0)))
//                                      (and (>= x 10) (= x.next 0))) :trans true))
//                            (define-fun invariant () Bool (! (>= x 0) :invar-property 0))
//                            (define-fun property () Bool (! (<= x 10) :live-property 1))
//                            """, PRED_CART, SEQ_ITP, true, List.of()},
//                         {"src/test/resources/testtest.system", PRED_CART, SEQ_ITP, true, List.of()},
//                        {"src/test/resources/counter2.system", PRED_CART, SEQ_ITP, false, List.of()},
//                        {"src/test/resources/counter3.system", PRED_CART, SEQ_ITP, true, List.of()},
//                        {"src/test/resources/counter4.system", PRED_CART, SEQ_ITP, false, List.of()},
//                        {"src/test/resources/test.system", PRED_CART, SEQ_ITP, true, List.of()}
//                        {"src/test/resources/byte_add_1_safe.c.aig", PRED_CART, SEQ_ITP, true, List.of(2,8)},
//                        {"src/test/resources/byte_add_unsafe.c.aig", PRED_CART, SEQ_ITP, false, List.of(2,4)},
//                        {"src/test/resources/interleave_bits_safe.c.aig", PRED_CART, SEQ_ITP, true, List.of(2,4,8)},
                });
    }

    public void test() throws Exception {

    }
    @ParameterizedTest(name = "{index}: {0}, {1}, {2}, {3}")
    @MethodSource("data")
    public void testKFair(String filePath, StsConfigBuilder.Domain domain, StsConfigBuilder.Refinement refinement, boolean isSafe, List<Integer> acceptingStateIds) throws Exception {
        this.filePath = filePath;
        this.domain = domain;
        this.refinement = refinement;
        this.isSafe = isSafe;
        this.acceptingStateIds = acceptingStateIds;
        STS sts;
        if(filePath.endsWith("cfa")) {
            CFA cfa = CfaDslManager.createCfa(new FileInputStream(filePath));
            Expr<BoolType> prop = True();
            var stsAsMono = new CfaToMonolithicAdapter(cfa).getMonolithicExpr();
            var pos = stsAsMono.getVars().stream().findFirst().get();
            for (var x : acceptingStateIds) {
                prop = And(prop, Neq(pos.getRef(),Int(x)));
            }
            sts = new STS(stsAsMono.getInitExpr(), stsAsMono.getTransExpr(), prop);
        } else {
            final StsSpec spec = StsDslManager.createStsSpec(new FileInputStream(filePath));
            if (spec.getAllSts().size() != 1) {
                throw new UnsupportedOperationException("STS contains multiple properties.");
            }
            sts = Utils.singleElementOf(spec.getAllSts());
        }

        var kFairChecker = new KFairChecker<ExplPrec>(sts,new TempChecker<>(), Z3LegacySolverFactory.getInstance(), KFairChecker.Mode.K_FAIR, new ConsoleLogger(Logger.Level.VERBOSE));

        Assertions.assertEquals(isSafe, kFairChecker.check().isSafe());

    }
    @ParameterizedTest(name = "{index}: {0}, {1}, {2}, {3}")
    @MethodSource("data")
    public void testRlive(String filePath, StsConfigBuilder.Domain domain, StsConfigBuilder.Refinement refinement, boolean isSafe, List<Integer> acceptingStateIds) throws Exception {
        this.filePath = filePath;
        this.domain = domain;
        this.refinement = refinement;
        this.isSafe = isSafe;
        this.acceptingStateIds = acceptingStateIds;
        STS sts;
        if(filePath.endsWith("cfa")) {
            CFA cfa = CfaDslManager.createCfa(new FileInputStream(filePath));
            Expr<BoolType> prop = True();
            var stsAsMono = new CfaToMonolithicAdapter(cfa).getMonolithicExpr();
            var pos = stsAsMono.getVars().stream().findFirst().get();
            for (var x : acceptingStateIds) {
                prop = And(prop, Neq(pos.getRef(),Int(x)));
            }
            sts = new STS(stsAsMono.getInitExpr(), stsAsMono.getTransExpr(), prop);
        } else {
            final StsSpec spec = StsDslManager.createStsSpec(new FileInputStream(filePath));
            if (spec.getAllSts().size() != 1) {
                throw new UnsupportedOperationException("STS contains multiple properties.");
            }
            sts = Utils.singleElementOf(spec.getAllSts());
        }


        var rLiveChecker = new RLiveChecker<ExplPrec>(
                new StsToMonolithicAdapter(sts).getMonolithicExpr(),
                new TempChecker<>(),
                true,
                false,
                Z3LegacySolverFactory.getInstance(),
                new ConsoleLogger(Logger.Level.VERBOSE));

        Assertions.assertEquals(isSafe, rLiveChecker.check().isSafe());
    }


//    @Test
//    public void testRlivewithAiger() throws Exception {
//        if (filePath == null || !filePath.endsWith("aig")) {
//            // skip non-aag parameter sets
//            return;
//        }
//        final STS sts = AigerToSts.createSts(AigerParser2.parse(filePath));
//        var rLiveChecker = new RLiveChecker<ExplPrec>(StsToMonolithicExprKt.toMonolithicExpr(sts), new TempChecker<>(), true, false);
//        Assert.assertEquals(isSafe, rLiveChecker.check().isSafe());
//    }




}
