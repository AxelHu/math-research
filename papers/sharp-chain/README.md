<!-- 185 combinatorics -->
# The sharp distance from a weighted order to a chain

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SharpChain.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $M$ be the least mass outside a chain and $P$ the mass of ordered incomparable pairs. On a lattice with a strictly increasing integer rank of span $d\ge2$, the sharp inequality is
$$
 M^2\le A_d P,\qquad A_d=\lfloor d/2\rfloor+\frac{11}{189}(d\bmod 2).
$$
This matches the examples in preprint 181 on quantitative uncrossing. A projective plane of order four accounts for the parity correction. Equality and a stability estimate uniform in the rank identify the intervals that carry the mass.

In rank three, if the positive masses contain no such plane and $M>0$, then $P/M^2\ge757/800$. Equality holds on the uniform plane with one incidence deleted. Up to this boundary, except for that law, the distance of the normalized internal law from the uniform law of a unique nearby plane is at most $\sqrt{50(P/M^2-189/200)/21}$ in total variation. Both this constant and a separate envelope for the mass outside the plane are sharp.

For finite support, large bounds on the number of points per rank give exact formulas, also with a simultaneous total budget. If all ranks have the same capacity $W\ge9600$, the optimum drops by $(d-3(d\bmod2))/(2W)$. Unequal capacities can force additional planes. An intrinsic sampling bound needs no rank as input and allows exceptional configurations.

## Verification

The Lean development proves the upper bound from the order, rank and measure hypotheses for **all finite measures**. The order must be jointly measurable. The rank need not be measurable or modular. The result applies to bounded join semilattices and more generally to bounded partial orders satisfying the stated rectangle condition across consecutive ranks.

- [Windows](../../formal/SharpChain/Windows.lean), [replacement](../../formal/SharpChain/Replacement.lean), [energy](../../formal/SharpChain/Energy.lean) and [finite supports](../../formal/SharpChain/FiniteSupport.lean) start with the actual weights and select a maximum chain. Endpoints need not be in the support.
- [Augmentation](../../formal/SharpChain/Augment.lean), [integer bounds](../../formal/SharpChain/Edges.lean) and [threshold counts](../../formal/SharpChain/Augmented.lean) give the estimates on graphs without four-cycles.
- [Meshes](../../formal/SharpChain/Mesh.lean), [profiles](../../formal/SharpChain/Profiles.lean) and [payments](../../formal/SharpChain/Payments.lean) integrate the inequalities by exact finite sums. [The path argument](../../formal/SharpChain/PathForm.lean) gives the parity constant. [The finite theorem](../../formal/SharpChain/Sharp.lean) includes attainment of the minimum over chains.
- [Empirical counts](../../formal/SharpChain/Sample.lean), [quadratic error](../../formal/SharpChain/Penalty.lean), [product integrals](../../formal/SharpChain/Product.lean) and [the measure theorem](../../formal/SharpChain/Law.lean) prove the bound with $M$ defined by an infimum and $P$ by product measure. The arbitrary-measure proof avoids measurable selection and includes the zero measure.

- [Plane](../../formal/SharpChain/Plane.lean), [realizations](../../formal/SharpChain/Realize.lean) and [probability witnesses](../../formal/SharpChain/ProbabilityWitness.lean) construct finite lattices, normalized laws and attaining chains. The point set for the plane is cyclic of order 21.
- The [capacity theorem](../../formal/SharpChain/LawProfile.lean) includes joint constraints on layer sizes and total support. Put $b=d\bmod2$ and $a=(d-3b)/2$. A sufficient range is $W_i\ge k$, $n\ge qa+42b$, with $9600\le k\le q$ and $1/k+(k+42)/(q(q+1))\le1/9600$. This includes $k=q=19221$ and $(k,q)=(10000,50000)$. A [width restriction](../../formal/SharpChain/WholeWidth.lean) on the entire lattice caps the layer capacities by that width.
- [Universal sharpness](../../formal/SharpChain/LawUnrestricted.lean) proves leastness for any restriction on total mass admitting 1. A finite support law with $P>0$ attains the unrestricted constant exactly when $d=3$.

The classification of all equality laws, stability, the first gap and tolerance of rank violations are manuscript arguments.

~~~sh
lake build SharpChain
lake env lean -t0 -DwarningAsError=true papers/sharp-chain/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/sharp-chain/Audit.lean
lake env leanchecker -v SharpChain
lake env leanchecker --fresh -v SharpChain
~~~
