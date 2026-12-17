<!-- 168 geometry -->
# Conditional convolution, projection exceptions and pinned graphs

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ConditionalPowers.lean) · [Audit](Audit.lean)

Let $Y\subset\mathbb R^m$ be a real analytic image of a finite product
of self-similar sets, with Hausdorff dimension $t>k$. No arithmetic,
rotation or separation hypothesis is imposed.

* The set of $k$-planes onto which $Y$ projects to zero volume has
  Hausdorff dimension at most $k(m-k)+k-\lceil t\rceil$. This is sharp
  for every real $t\in(k,m]$. Outside countably many rank obstructions,
  the remaining exceptional set has dimension at most $k(m-k)+k-r$,
  where $r$ is the generic differential rank of the analytic map.
* Order a graph starting with independent pinned vertices, with at
  most $k$ earlier neighbors at each later vertex. For a full-dimensional
  set of choices of pins from $Y$, the list of edge lengths of points
  of $Y$ has positive volume. One may mix strictly convex norms
  analytic off zero and inner products. The threshold is optimal for
  the class of graphs, already for stars.

There are absolute continuity and exact conditional dimension results
for measures. In particular, for affine images the projection density
itself has an $L^1$ power modulus of translation and belongs to
$L^{1+\varepsilon}$ off the specified exceptional set.

The new estimate is for independent sums of a **conditional** law:
one first prescribes a small cell of a projection and then convolves
in the transverse directions. It uses the
[product dimension formulas](../resonant-clocks/),
[countable tests](../product-fibres/) and
[simultaneous caps and localization](../tangent-bands/).
For the integer sharpness examples see [null projections](../gaussian-pins/).

## Verification

**Selected arguments only.** Lean checks information and weight
bookkeeping on finite histories, the near-zero characteristic function
bound, the common offset and backward iteration, a finite operator
interpolation estimate, tube extraction and window exponents, rank
and codimension calculations, and nonconstancy of the squared-distance
row along an analytic pin patch. The conditional convolution theorem,
Fourier estimates, dimension and absolute continuity conclusions are
manuscript proofs, not end-to-end Lean theorems.

From the repository root:

```sh
lake build ConditionalPowers
lake env leanchecker --fresh ConditionalPowers
lake env lean -t0 -DwarningAsError=true papers/conditional-powers/Audit.lean
```
