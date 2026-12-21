<!-- 277 geometry -->
# A strict improvement for planar pinned distances

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/PlanarPins.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For independent planar source and pin laws the paper proves absolute continuity of the source distance law at almost every sampled pin when both lower local dimensions are at least $5/4-1/200000000$. More generally, given $3s_0+t_0=5$ with $1/2<t_0<2$, put $b=(2-t_0)/3$, $w=1-2b$ and $m=\min(b,w)$. Both lower dimension thresholds can be decreased by $w m^2/(25000000 b)$. The argument in Section 2 uses the local counting method of [Preprint 273](../irregular-pins/paper.pdf).

The proof first shows that a large band forces lower bounds on both spatial mass profiles. A positive trace expansion controls the number of exceptional unit frequency intervals in each pin square. The final angular estimate allows those exceptional lists to vary with the square.

## Verification

The 52-module library PlanarPins checks selected implications of the proof in Lean 4.29.0. It imports IrregularPins. The statement file identifies the main declarations and the audit visits every declaration from the library.

- Section 2 starts from finite probability and information tests, including the two conditional budgets, list sizes, and arbitrarily precise approximations. Trial.bridge and Steps.witness lead to the rigidity and stability statements. The line parameters and the stated symmetric improvement are checked exactly.
- Section 4 starts from a nonnegative cyclic phase representation, countable singular values representing the trace, and the input operator estimates. Trace.Packet.formula derives the Gaussian identity. Trace.Data.gaussian proves the iteration, and Trace.Data.selection uses the second difference and overlapping unit intervals to count exceptional frequencies.
- Sections 6–9 use angular mass and incidence hypotheses, a general probability measure and Bochner integrals. The final estimates planar_score and planar_with_tail allow an exceptional list depending on the pin and yield a negative power for the squared norm.

The construction of these inputs for arbitrary Borel measures, the analytic restriction and stationary phase estimates, and the passage to absolute continuity remain paper proofs.

From the repository root, run

```sh
lake build PlanarPins
lake env lean -t0 -DwarningAsError=true papers/planar-pins/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/planar-pins/Audit.lean
lake env leanchecker -v PlanarPins
lake env leanchecker -v --fresh PlanarPins
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
