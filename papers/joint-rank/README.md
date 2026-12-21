<!-- 259 geometry -->
# Dimension and disintegration of nonlinear images of independent conformal measures

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/JointRank.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

AxelHu, with Codex · Preprint 259 · December 2026

For a product of independent, totally nonlinear analytic conformal measures with dimensions $s_i$, the local dimension of a smooth observation $F$ is almost surely
$$
\min_{J}\left(\operatorname{rank} D_J F+\sum_{i\notin J}s_i\right).
$$
The derivative is taken in the intrinsic spaces of the factors. Overlaps are allowed. For analytic $F$ the conditional law almost surely has the remaining dimension. For smooth $F$ the paper gives a local constant-rank criterion and examples showing why an assumption of this type matters.

Theorem 1.2 allows extra independent exact dimensional factors. The sharp differential lower bound uses [the weighted-basis formula and consecutive ranges estimate](../joint-images/paper.pdf) in Sections 2–3 of Preprint 263. Strict inequalities give absolute continuity and the conditional dimension. Section 2 uses [Preprint 292](../derivative-decay/) for the joint scale and direction of a random derivative. See also [Preprint 294](../smooth-dissonance/) for the two-source argument.

Sections 9–10 treat finite regularity and smooth critical maps. The final construction prescribes any joint law on $0\le u\le v\le s$ for the two local dimensions of the conditional probabilities. A weakly continuous version has full fibre support and no atoms at every output in the image. The dimension assertions hold at almost every output and almost every point for its conditional probability.

## Lean coverage

The library formalizes the finite-dimensional flag estimate used in the
rank argument. The entry point is `import JointRank`. It imports twelve
modules. `JointRank.Flags` has no dependency on any other project module
and suffices for the discrete identities and both finite minima.

### Main statements

Write \(J_x=\{i:u_i<x\}\), where the truncation widths lie in \([0,L]\).
For a fixed linear map \(T:X\to E\) and fixed subspaces \(V_i\le E\), put
\[
 U_J=\sum_{i\in J} V_i,\quad r(J)=\dim U_J,\quad
 B(J)=\dim(U_J+\operatorname{im} T),\quad p=\dim X,\quad D=\dim E.
\]
For real \(t\) and signed \(s_i\) the charge of \(J\) is
\[
 c(J)=\max\{r(J),t-p+B(J)\}+\sum_{i\notin J}s_i .
\]
For input widths \(l\) and output widths \(m\), write
\[
 P=DL-\sum m_i+\max_{0\le h\le L}
       \left(th-\sum_i(h-l_i)_+\right)+\sum_i s_i u_i .
\]

* `gain_eq_layers` and `paid_eq_layers` give the discrete identities
  directly from finite cardinalities. `cut` counts strictly positive
  increments and is the first optimal cut, including on plateaus.
  `grid_min_bound` gives the signed rounding correction if ranks are only
  known at integer thresholds.
* `realCut` is zero, an input width, or the endpoint. `grid_cut` proves
  that the earliest optimizer commutes with taking floors at an integral
  endpoint. `real_min_bound` removes rounding losses under the rank
  identities at every positive threshold through \(L\).
* `common_bases` fixes finite pools before any widths are specified.
  For each configuration one pair of actual bases works at every threshold.
  The input vectors surviving at \(x\) project under \(T\) to a basis
  of the image modulo \(U_{J_x}\), as proved in `active_inputs_independent`
  and `active_inputs_span`. The map may have a kernel. `basis_bound` gives
  \(P\ge L\min_J c(J)\), and `basis_annular` restricts the minimum to
  \(r(J)<D\) when \(r(J_L)<D\).
* `uniform_tests` and `TestBound.dyadic_vectors` control evaluations on the
  chosen vectors from estimates on the given generators. The constants are
  uniform over scales and choices of the flag, for fixed linear data.
  `paid_split` splits the optimized expression exactly at any intermediate
  threshold. With generator bounds \(2^{u_i}\) for \(u_i<L\), a tested
  value at least \(a2^L\) and a fixed integer gap \(d\) with
  \(C<a2^d,\ d\le L\), `TestBound.dyadic_annular` yields
  \[
    P\ge (L-d)\min_{r(J)<D}c(J)+d\min_J c(J).
  \]
  This conclusion allows approximate smallness on the generators.

The geometric application must supply the generating vectors, the
evaluation bounds and the finite peak witnesses. The library does not
prove estimates uniform in arbitrary varying matrices, Frostman or Fourier
bounds, or the nonlinear dimension conclusion of the paper.

[Typical and prescribed fibres of Cantor products](cantor-fibres.md) gives a translated Fourier estimate for a regular factor plus a curved Cantor factor and a smooth submersion with prescribed conditional dimensions. [Finite checks](../../tools/check_cantor_fibres.py).

## Verification

From the repository root, using its pinned Lean toolchain, run

~~~sh
lake build JointRank
lake env lean -t0 -DwarningAsError=true papers/joint-rank/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/joint-rank/Audit.lean
lake env leanchecker -v JointRank
lake env leanchecker -v --fresh JointRank
~~~

The statement file prints the main signatures. The audit walks the declarations in the library and checks their axiom dependencies. Kernel replay covers the Lean files only.
