<!-- 251 geometry -->
# Exact overlaps with dependent rotations

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/DependentRotations.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Revision 4, December 2026. For a stationary finite-alphabet source, suppose the independent product of the past and future marginals is absolutely continuous with respect to the actual two-sided law. In the affine span of the attractor, Theorem 11.1 computes the exact dimension of the coded measure and its conditional dimensions on invariant fibres. It uses the entropy rates of the **exact maps on the quotients**, with arbitrary orthogonal parts and arbitrary exact relations.

* Sections 2–3 prove a quantitative comparison for quasi-Bernoulli laws using two families of orthogonal projections.
* Sections 12–16 give the general argument. At a cost tending to zero in total variation, a word rotation can be coupled to Haar measure in the connected semisimple directions with stretched exponential accuracy. The conditioning can include the counts, the remaining group coordinate and the entire exterior of the word.
* Sections 17–20 give an ambient-space criterion, a one-dependent counterexample for the opposite direction of absolute continuity, a bounded comparison for quasi-Bernoulli laws and integrability bounds from one random cut.

See also [the preceding result for quasi-Bernoulli sources](../dependent-overlaps/).

## Verification

The [Lean sources](../../formal/DependentRotations/) prove the weak fourth variation estimate for nested projections, its use with the stationary word identities and the quasi-Bernoulli bounds, and the resulting power estimate for the random cut. The comparison theorem in `StationaryMatrix.lean` keeps the exact letter counts. For each requested accuracy and polynomial Lipschitz bound the same change of word law works for all the allowed tests. The companion theorem transfers a rare-event estimate back to the original source.

The [reader](Statement.lean) also derives the comparison from positive
normalized cylinder masses, the two marginal identities and the lower
and upper product bounds. Its law is chosen before the test function.

The entry points `matrix_compare_rotations` and `matrix_rare_rotations` use a compact Hausdorff group, its continuous faithful finite-dimensional real orthogonal representation, a finite set of letters generating a dense subgroup, and the hypotheses `StationaryWords` and `WordSource` on the cylinder probabilities. The proof constructs short nets of equal-count word ratios on the closed derived subgroup of the identity component. It proves openness of that component, the spanning of the tangent space by brackets and the quantitative commutator approximation. It uses the operator norm for the matrix distance. No group approximation bound or mixing rate is a hypothesis.

The [algebraic group results](../../formal/DependentRotations/WeakAlgebraicGroup.lean) identify that closed subgroup with the algebraic derived group of the identity component and prove that it is connected and perfect. A single approximate commutator at each correction step gives an approximation to every element by a product of equal-count word ratios. The number of factors is at most a constant times $\log(1/\varepsilon)^{\log 5/\log(3/2)}$ for every sufficiently large common block length. This counts pairs of words. Each word has the chosen block length. The exponent is independent of dimension. Separately, two commutators give an exact local representation. At each sufficiently small scale $s$, their first entries can be fixed for the entire ball of radius $s^2$, with all four entries at distance $O(s)$ from the identity.

The following additional lifting results use the same compact group and representation. They concern the algebraic derived group $H$ of the identity component. Distances use the operator norm. At each sufficiently small $s>0$, choose $a,b\in H$ with $d(a,1)+d(b,1)\le Ms$ and keep them fixed. Then every Lipschitz path $x$ on $[0,1]$ in $H$ starting at the identity with Lipschitz constant $L\le\eta s$ has a lift
$$
x(t)=[a,u(t)][b,v(t)],\qquad u(0)=v(0)=1 .
$$
The pair $(u,v)$ has Lipschitz constant at most $CL/s$ in the sum metric. The choice of $a,b$ works for all these paths. See [`algebraic_path`](../../formal/DependentRotations/WeakUnitPath.lean) and the lower bound [`necessary_cost`](../../formal/DependentRotations/WeakLiftCost.lean) on the order of the lifting cost.

More generally [`algebraic_tree`](../../formal/DependentRotations/WeakAlgebraPath.lean) treats arbitrary rooted partially ordered sets in which the predecessors of each vertex form a chain. The target increments are bounded by differences of a height function between $0$ and $\eta s$. The lifts obey the corresponding estimate with factor $C/s$ on every comparable pair. The proof combines [a local correction bound](../../formal/DependentRotations/WeakLocalMap.lean) with finite trees and compactness. Equal targets on unrelated branches may have different lifts.

The dimension statements, the general change of law under absolute continuity in Sections 12–20 and the examples remain paper proofs.

From the repository root, run

```sh
lake build DependentRotations
lake env lean -t0 -DwarningAsError=true papers/dependent-rotations/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/dependent-rotations/Audit.lean
lake env leanchecker -v DependentRotations
lake env leanchecker -v --fresh DependentRotations
```

Run pdfLaTeX from this directory, repeating for cross-references.
