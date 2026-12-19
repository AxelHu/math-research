<!-- 160 additive -->
# Trace directions and parabola differences

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TraceDirections.lean) · [Sharp examples and packing statements](SharpStatement.lean) · [Audit](Audit.lean)

Let E be the degree-m extension of a finite field of order q. If a Sidon set lies in a W-dimensional affine space of E² and the relative traces of its nonvertical slopes take only boundedly many values, it has size O(q^(m/2) + q^(W−m)). The same holds after a polynomial of bounded positive degree. Here m is fixed and the characteristic is sufficiently large. No graph or algebraic parametrization of the set is assumed.

Two related results address a parabola filtered by absolute traces of univariate polynomials. They force common differences with large Sidon subsets of bounded-complexity varieties, under the dimension and test conditions of Theorems 1.2 and 1.3. The reverse direction requires that the span of the testing polynomials contain no polynomial of degree one. These are restrictions on particular ways of fitting layers together, not a bound for arbitrary infinite Sidon sets.

## Verification

**Selected algebraic and counting steps only.** Lean checks the paired-rank obstruction, weighted tangent-matrix orthogonality bound, independence of squares from the support rank hypothesis, mixed-coefficient comparisons, matching and reparametrizing parabola pairs, and the packing and vertical-pair inequalities. Lean also constructs both actual sharpness examples in §1: the trace-zero subspace parabola of cardinality `q^j` in dimension `m+j`, and the half-degree subfield parabola of cardinality `q^(m/2)` in dimension `m`, with an explicit existence proof for a nonzero trace-zero multiplier. Both are proved Sidon with one trace value on all nonvertical pairs. For signed and translated parabola layers it proves the packing inequality from genuine disjointness of the nonzero differences.

The geometric classification and character-sum estimates needed for the main theorems are still manuscript proofs, not formalized end to end.

From the repository root with the pinned Mathlib cache:

~~~sh
lake build TraceDirections
lake env leanchecker --fresh TraceDirections
lake env lean -t0 -DwarningAsError=true papers/trace-directions/SharpStatement.lean
lake env lean -t0 -DwarningAsError=true papers/trace-directions/Audit.lean
~~~
