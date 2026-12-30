<!-- 390 algebra -->
# Weights on affine Springer fibers and punctual Hilbert schemes

[PDF, 32 pages](paper.pdf) · [TeX](paper.tex) · [Sections](defect/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/FlagNormal.lean)

Weight defects compare affine Springer fibers with the compactified
Jacobians of all branch blocks and with punctual Hilbert schemes.
The split application takes the first Tor calculation from
[the flags paper](../flags/). For (2, 2, 4, 4, 6, 6) it gives six
odd classes per determinant component.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean verifies the frame eliminant, the four-frame calculation when
multiplication by two is injective, and the socle implication with the
stated separation hypotheses in Section 16. The geometry behind the
evaluations, mixed Hodge theory, homological comparison and numerical
Betti numbers use the paper.

[Build and replay](../../standalone/curve-flags/) · 1 modules in the lists below · 3 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [defect](../../standalone/curve-flags/checks/defect-axioms.lean) | [List](../../standalone/curve-flags/evidence/defect-modules.list) | `Flags.frame_eliminant`, `Flags.four_frames`, `Flags.torsion_is_socle` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
