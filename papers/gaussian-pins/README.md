<!-- 153 geometry -->
# Null projections and singular projections with interior

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/GaussianPins.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Two answers to [Jin and Sahlsten, §10, “The planar set theorem”](https://arxiv.org/pdf/2609.29301v2#page=27).

* Dense rotations and dimension greater than one do **not** guarantee
  positive length of every orthogonal projection of a planar self-similar
  set. An example with 169 maps, contraction $1/125$ and strong separation
  has length zero on a dense $G_\delta$ set of directions.
* A projection of normalized Hausdorff measure can be **purely singular**
  even though its support contains an interval. In our example, the
  interval property holds in every direction, and singularity holds on
  a dense $G_\delta$ set of directions.

In a separate paired construction, both systems have the **same linear part, number of maps and
dimension**. A single dense $G_\delta$ works for every admissible size
and every rational dimension in $(1,2)$. The construction uses
$b=(3+4i)^n$ and any integer
$5^{n+15}\le M\le 5^{2(n-19)}$. The first nonempty window occurs at
$n=53$, where $M=5^{68}$. For dimension $p/q$ set $n=qk$ and
$M=5^{pk}$. The exact conditions are $(p-q)k\ge15$ and
$(2q-p)k\ge38$. The uniform choice $k=38$ is optimal **for this
window**.

Two further pairs use only **one change of translation** per pair.
In one pair the residual zero length becomes a uniform positive lower
bound in every direction. In the other, residual empty interior becomes
an interval of uniformly positive length in every direction. These
pairs may differ. On the common residual set, all six natural laws have
purely singular projections. For each such direction the fibres have
zero Hausdorff measure in the critical dimension $s-1$ for
Lebesgue-almost every parameter. This leaves open the question of
equality of fibre dimensions on projections of positive length.

## Verification

[AllPairs](../../formal/GaussianPins/AllPairs.lean) gives the joint
statement for [the prescribed sizes](../../formal/GaussianPins/ExactPins/Interval.lean)
and the rational scales. The theorem `FibreCost.exact_all_pairs`
chooses the residual set before the parameters and retains the witnesses
when applying the [slicing estimate](../../formal/GaussianPins/FibreCost/Planar.lean).
`FibreCost.rational_all_pairs` and `FibreCost.at_scale` give the
uniform and fraction-dependent versions.

The [169-map example](../../formal/GaussianPins/Small.lean), the
[explicit pair](../../formal/GaussianPins/Examples.lean) and the
[paired density theorem](../../formal/GaussianPins/ThinLimit.lean)
remain available through the same Lean entry point. The formal proofs
use deterministic rectangular grids. The [coverage notes](LeanCoverage.md)
explain this choice, the three additional imports and the statements
that concern dimension and Hausdorff measure.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build GaussianPins
lake env lean -t0 -DwarningAsError=true papers/gaussian-pins/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/gaussian-pins/Audit.lean
lake env leanchecker -v GaussianPins
lake env leanchecker --fresh -v GaussianPins
~~~
