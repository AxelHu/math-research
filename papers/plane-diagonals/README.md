<!-- 198 algebra -->
# Stabilization of double diagonal sections on plane curves

AxelHu, with Codex · Preprint #198 · 20 December 2026

[Paper](paper.pdf) · [TeX](paper.tex) · [Finite checks](../../tools/check_plane_diagonals.py) · [Lean statements](Statement.lean) · [Audit](Audit.lean)

Consider symmetric sections in q variables of degree m in each variable that vanish twice whenever two arguments coincide. On a general smooth plane curve of degree e, for 0 ≤ m ≤ 2e − 6 the largest possible q is

$$
 Q(m)=\left\lfloor\frac{(m+2)(m+4)}{8}\right\rfloor .
$$

This works over algebraically closed fields of every characteristic. For even m the last space is spanned by a squared evaluation determinant. For m congruent to 3 modulo 4 it is spanned by the evaluation determinant of a twisted cotangent bundle. Both spaces have dimension one. For m = 2t − 3 with t even the maximal minors of the evaluation matrix give at least t² − 1 independent sections. The paper makes no claim of equality in this last lower bound.

The last space agrees with the one on the plane in both one-dimensional cases. All restriction maps from the plane are isomorphisms exactly when e > 2m. For m < e ≤ 2m the two-variable cokernel has dimension $\binom{2m-e+2}{2}$. In characteristic two the first differential detects this defect. The plane quartic with m = 2 already has an extra two-variable section, although the last space has three variables and dimension one.

## Verification

The [Lean library](../../formal/PlaneDiagonals.lean) proves the full graph bounds in Propositions 4 and 6, including Lemmas 3 and 5. It uses [#196](../line-arrangement-cutoff/) for the exchange theorem with parameter three.

- [Exchange hypotheses](../../formal/PlaneDiagonals/Clique.lean) and [double counting](../../formal/PlaneDiagonals/Balance.lean) grow a clique of zero-label vertices. A [square identity](../../formal/PlaneDiagonals/Cutoff.lean) gives the common cutoff without case splitting.
- For degree parameter two a [maximizing vertex](../../formal/PlaneDiagonals/Leaves.lean) has only leaves as neighbors. Moving those leaves to any missing target would isolate it.
- [Freeze the clique](../../formal/PlaneDiagonals/Freeze.lean) and [change the labels](../../formal/PlaneDiagonals/Reduction.lean). The parameter drops to two or three. The [outside graph](../../formal/PlaneDiagonals/Centers.lean) determines the [full graph](../../formal/PlaneDiagonals/Top.lean).
- [Prescribing the clique](../../formal/PlaneDiagonals/AllCliques.lean) gives both [support theorems](../../formal/PlaneDiagonals/Ends.lean). The standalone file expands the count of distinct exchanges and the target graphs.

Specialization, the passage from geometric evaluations to graphs, conic interpolation and the restriction theorem are proved in the paper.

~~~sh
lake build PlaneDiagonals
lake env lean -t0 -DwarningAsError=true papers/plane-diagonals/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diagonals/Audit.lean
lake env leanchecker -v PlaneDiagonals
lake env leanchecker --fresh -v PlaneDiagonals
~~~

## Reproduction

Run `python3 tools/check_plane_diagonals.py` with Python 3.10 or newer. The script enumerates small admissible graph candidates for three through six lines and removes graphs that cannot meet the exchange counts. It also computes 75 rank differences on smooth characteristic-two test curves of degrees three through twelve, using the tangent derivative in two arguments. The proofs do not depend on these tests.

For the PDF run `pdflatex -halt-on-error paper.tex` in this directory until the references settle.
