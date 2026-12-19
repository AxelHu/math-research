<!-- 153 geometry -->
# Null projections and singular projections with interior

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/GaussianPins.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Two answers to [Jin and Sahlsten, §10, “The planar set theorem”](https://arxiv.org/abs/2609.29301v2).

* Dense rotations and dimension greater than one do **not** guarantee
  positive length of every orthogonal projection of a planar self-similar
  set. An example with 169 maps, contraction $1/125$ and strong separation
  has length zero on a dense $G_\delta$ set of directions.
* A projection of normalized Hausdorff measure can be **purely singular**
  even though its support contains an interval. In our example, the
  interval property holds in every direction, and singularity holds on
  a dense $G_\delta$ set of directions.

The two phenomena occur for a pair with the same linear part, number of
maps and dimension, on the same dense $G_\delta$. In the paper the common
dimensions attainable this way are dense in $[1,2]$. The null example
disproves the positive-length assertion; it does not decide the fibre
question restricted to projections of positive length.

## Verification

The [169-map example](../../formal/GaussianPins/Small.lean) and
[explicit twin pair](../../formal/GaussianPins/Examples.lean) have
end-to-end Lean proofs. These use the complex plane, with the orthogonal
coordinate $P_v(z)=\operatorname{Re}(vz)$ for $|v|=1$.

For the pair this includes the common Hausdorff dimension strictly between
one and two, positivity and finiteness of the corresponding Hausdorff
measure, its normalization by equal weights, all-direction interval
inclusion in the projected support, and the residual nullity and pure
singularity statements. The Fourier argument in Lean uses a recursion
and Kolmogorov's zero-one law. For the null-projection side, [rational dimensions](../../formal/GaussianPins/DarkDimensions.lean)
gives an end-to-end example at **every rational dimension** strictly between
one and two, with one dense $G_\delta$ working simultaneously for all of
them. The base is $(3+4i)^{2q}$ and the square grid has side $5^p$, giving
dimension $p/q$ exactly. Thus the closed-interval approximation, including
the endpoints, is formalized for this side. The full **paired** density theorem is now also formalized in
[ThinLimit](../../formal/GaussianPins/ThinLimit.lean): for the same base
and digit cardinality, the second attractor projects to an interval-containing
set in every direction, but its projected measure is purely singular on
the same residual set. See the [proof comparison](LeanCoverage.md) for the
deterministic digit-bank modification and the distinction between exact
rational attainment on the dark side and approximation for the pair.
The TeX/PDF's verification paragraph documents the earlier snapshot.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build GaussianPins
lake env lean -t0 -DwarningAsError=true papers/gaussian-pins/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/gaussian-pins/Audit.lean
lake env leanchecker -v GaussianPins
lake env leanchecker --fresh -v GaussianPins
~~~
