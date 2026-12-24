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
package hu.bme.mit.theta.sts.aiger;

import static hu.bme.mit.theta.core.type.anytype.Exprs.Ite;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.And;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.Bool;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.False;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.Iff;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.Not;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.True;

import hu.bme.mit.theta.common.collection.CollectionUtil;
import hu.bme.mit.theta.core.decl.Decls;
import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.anytype.Exprs;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.sts.STS;
import hu.bme.mit.theta.sts.STS.Builder;
import hu.bme.mit.theta.sts.aiger.elements.AigerNode;
import hu.bme.mit.theta.sts.aiger.elements.AigerSystem;
import hu.bme.mit.theta.sts.aiger.elements.AigerWire;
import hu.bme.mit.theta.sts.aiger.elements.AndGate;
import hu.bme.mit.theta.sts.aiger.elements.FalseConst;
import hu.bme.mit.theta.sts.aiger.elements.InputVar;
import hu.bme.mit.theta.sts.aiger.elements.JusticeProperty;
import hu.bme.mit.theta.sts.aiger.elements.Latch;
import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** A converter from our internal AIGER representation to STSs. */
public final class AigerToSts {

    private AigerToSts() {}

    /**
     * Convert an AIGER system to an STS
     *
     * @param aigerSys AIGER system
     * @return STS
     */
    public static STS createSts(final AigerSystem aigerSys) {
        final Builder builder = STS.builder();

        final Map<AigerNode, VarDecl<BoolType>> vars = CollectionUtil.createMap();
        aigerSys.getNodes().forEach(n -> vars.put(n, Decls.Var(n.getName(), Bool())));

        for (final AigerNode node : aigerSys.getNodes()) {
            if (node instanceof InputVar) {
                // Do nothing
            } else if (node instanceof FalseConst) {
                transformFalseConst(builder, vars, (FalseConst) node);
            } else if (node instanceof Latch) {
                transformLatch(builder, vars, (Latch) node);
            } else if (node instanceof AndGate) {
                transformAndGate(builder, vars, (AndGate) node);
            } else {
                throw new UnsupportedOperationException(
                        "Unknown node: " + node.getClass().getName());
            }
        }

        final AigerWire outputWire = aigerSys.getOutput().getInWire();
        if (outputWire.isPonated()) {
            builder.setProp(Not(vars.get(outputWire.getSource()).getRef()));
        } else {
            builder.setProp(vars.get(outputWire.getSource()).getRef());
        }
        return builder.build();
    }

    public static STS createLivenessSts(final AigerSystem aigerSys, final int justiceIndex) {
        final Builder builder = STS.builder();

        final Map<AigerNode, VarDecl<BoolType>> vars = CollectionUtil.createMap();
        aigerSys.getNodes().forEach(n -> vars.put(n, Decls.Var(n.getName(), Bool())));

        for (final AigerNode node : aigerSys.getNodes()) {
            if (node instanceof InputVar) {
                // Do nothing
            } else if (node instanceof FalseConst) {
                transformFalseConst(builder, vars, (FalseConst) node);
            } else if (node instanceof Latch) {
                transformLatch(builder, vars, (Latch) node);
            } else if (node instanceof AndGate) {
                transformAndGate(builder, vars, (AndGate) node);
            }
        }

        // Add invariant constraints
        if (aigerSys.getConstraints() != null) {
            for (final Integer literal : aigerSys.getConstraints()) {
                final int varId = literal / 2;
                final boolean negated = (literal % 2) == 1;
                final AigerNode node = aigerSys.getNodes().get(varId);
                final Expr<BoolType> expr = vars.get(node).getRef();
                builder.addInvar(negated ? Not(expr) : expr);
            }
        }

        final JusticeProperty justice = aigerSys.getJusticeProperties().get(justiceIndex);
        final Set<Integer> acceptanceLiterals = new LinkedHashSet<>(justice.getFairnessConstraints());
        if (aigerSys.getFairness() != null) {
            acceptanceLiterals.addAll(aigerSys.getFairness());
        }

        final List<Expr<BoolType>> acceptanceExprs = new ArrayList<>(acceptanceLiterals.size());
        for (final Integer literal : acceptanceLiterals) {
            final int varId = literal / 2;
            final boolean negated = (literal % 2) == 1;
            final AigerNode node = aigerSys.getNodes().get(varId);
            final Expr<BoolType> expr = vars.get(node).getRef();
            acceptanceExprs.add(negated ? Not(expr) : expr);
        }

        if (acceptanceExprs.isEmpty()) {
            builder.setProp(True());
        } else if (acceptanceExprs.size() == 1) {
            builder.setProp(acceptanceExprs.get(0));
        } else {
            // Degeneralize generalized Buchi acceptance with a pure-Boolean bit counter
            final int m = acceptanceExprs.size();
            final int numBits = Integer.SIZE - Integer.numberOfLeadingZeros(m - 1);
            final List<VarDecl<BoolType>> bits = new ArrayList<>(numBits);
            for (int j = 0; j < numBits; j++) {
                bits.add(Decls.Var("__justice_b" + j, Bool()));
            }
            builder.addInit(bitIndexEq(bits, 0));
            for (int j = 0; j < numBits; j++) {
                Expr<BoolType> nextBit = bits.get(j).getRef();
                for (int i = m - 1; i >= 0; i--) {
                    final int nextVal = (i + 1) % m;
                    final boolean curOn = ((i >> j) & 1) == 1;
                    final boolean nxtOn = ((nextVal >> j) & 1) == 1;
                    if (curOn != nxtOn) {
                        nextBit =
                                Ite(
                                        And(bitIndexEq(bits, i), acceptanceExprs.get(i)),
                                        nxtOn ? True() : False(),
                                        nextBit);
                    }
                }
                builder.addTrans(Iff(Exprs.Prime(bits.get(j).getRef()), nextBit));
            }
            builder.setProp(And(bitIndexEq(bits, 0), acceptanceExprs.get(0)));
        }
        return builder.build();
    }

    private static Expr<BoolType> bitIndexEq(
            final List<VarDecl<BoolType>> bits, final int value) {
        final List<Expr<BoolType>> conjuncts = new ArrayList<>(bits.size());
        for (int j = 0; j < bits.size(); j++) {
            final Expr<BoolType> ref = bits.get(j).getRef();
            conjuncts.add(((value >> j) & 1) == 1 ? ref : Not(ref));
        }
        return conjuncts.size() == 1 ? conjuncts.get(0) : And(conjuncts);
    }

    private static void transformFalseConst(
            final Builder builder,
            final Map<AigerNode, VarDecl<BoolType>> vars,
            final FalseConst falseConst) {
        builder.addInvar(Not(vars.get(falseConst).getRef()));
    }

    private static void transformLatch(
            final Builder builder,
            final Map<AigerNode, VarDecl<BoolType>> vars,
            final Latch latch) {
        if (latch.getInitValue() == Latch.InitValue.TRUE) {
            builder.addInit(vars.get(latch).getRef());
        } else if (latch.getInitValue() == Latch.InitValue.FALSE) {
            builder.addInit(Not(vars.get(latch).getRef()));
        }
        final AigerWire inWire = latch.getInWire();
        final AigerNode source = inWire.getSource();
        final Expr<BoolType> lhs = Exprs.Prime(vars.get(latch).getRef());
        final Expr<BoolType> rhs =
                inWire.isPonated() ? vars.get(source).getRef() : Not(vars.get(source).getRef());
        builder.addTrans(Iff(lhs, rhs));
    }

    private static void transformAndGate(
            final Builder builder,
            final Map<AigerNode, VarDecl<BoolType>> vars,
            final AndGate andGate) {
        final AigerWire inWire1 = andGate.getInWire1();
        final AigerWire inWire2 = andGate.getInWire2();
        final AigerNode source1 = inWire1.getSource();
        final AigerNode source2 = inWire2.getSource();
        final Expr<BoolType> lhs = vars.get(andGate).getRef();
        final Expr<BoolType> rhs1 =
                inWire1.isPonated() ? vars.get(source1).getRef() : Not(vars.get(source1).getRef());
        final Expr<BoolType> rhs2 =
                inWire2.isPonated() ? vars.get(source2).getRef() : Not(vars.get(source2).getRef());
        builder.addInvar(Iff(lhs, And(rhs1, rhs2)));
    }
}
