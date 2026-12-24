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

import static hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not;

import hu.bme.mit.theta.analysis.algorithm.bounded.MonolithicExpr;
import hu.bme.mit.theta.analysis.expl.ExplPrec;
import hu.bme.mit.theta.common.logging.NullLogger;
import hu.bme.mit.theta.solver.z3legacy.Z3LegacySolverFactory;
import hu.bme.mit.theta.vmt.VmtModel;
import hu.bme.mit.theta.vmt.VmtParser;
import hu.bme.mit.theta.vmt.VmtProperty;
import hu.bme.mit.theta.vmt.analysis.VmtToMonolithicExpr;
import java.nio.file.Path;
import java.util.List;
import org.sosy_lab.java_smt.SolverContextFactory;
import org.sosy_lab.java_smt.api.SolverContext;

/**
 * CLI entry point that parses a VMT-LIB file with {@link VmtParser} (from Theta's {@code vmt-mdd}
 * branch) and verifies its {@code :live-property} using {@link InfiniteRLiveChecker}.
 */
public final class InfiniteVmtCli {

    public static void main(final String[] args) throws Exception {
        if (args.length < 1) {
            System.err.println("Usage: InfiniteVmtCli <model.vmt> [maxIterations]");
            System.exit(2);
        }
        final Path vmtPath = Path.of(args[0]);
        final int maxIter = args.length >= 2 ? Integer.parseInt(args[1]) : 25;

        final MonolithicExpr mono;
        try (SolverContext ctx =
                SolverContextFactory.createSolverContext(SolverContextFactory.Solvers.Z3)) {
            final VmtModel model = VmtParser.parse(vmtPath, ctx.getFormulaManager());
            final List<VmtProperty> liveProps =
                    model.getProperties().stream()
                            .filter(p -> p.kind() == VmtProperty.Kind.LIVENESS)
                            .toList();
            if (liveProps.size() != 1) {
                System.out.println("UNSUPPORTED(liveProps=" + liveProps.size() + ")");
                return;
            }
            final VmtToMonolithicExpr conv =
                    new VmtToMonolithicExpr(model, ctx, liveProps.get(0));
            final MonolithicExpr raw = conv.getMonolithicExpr();
            // VMT :live-property p specifies FG(p); InfiniteRLiveChecker expects bad event b = !p.
            mono =
                    new MonolithicExpr(
                            raw.getInitExpr(),
                            raw.getTransExpr(),
                            Not(raw.getPropExpr()),
                            raw.getTransOffsetIndex(),
                            raw.getVars());
        }

        final var checker =
                new InfiniteRLiveChecker<ExplPrec>(
                        mono,
                        Z3LegacySolverFactory.getInstance(),
                        NullLogger.getInstance(),
                        maxIter);
        final var res = checker.check();
        if (res.isSafe()) {
            System.out.println("RESULT: SAFE");
            for (String line : checker.getDiscoveredProofLog()) {
                System.out.println("  PROOF: " + line);
            }
        } else if (res.isUnsafe()) {
            System.out.println("RESULT: UNSAFE");
            for (String line : checker.getDiscoveredProofLog()) {
                System.out.println("  WITNESS: " + line);
            }
        } else {
            System.out.println("RESULT: UNKNOWN");
        }
    }
}
