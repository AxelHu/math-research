<!-- 147 additive -->
# Alternating square-root peaks in an infinite Sidon set

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SidonPeaks.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a large fixed prime power $q$, put $Q_i=q^{2^i}$ and

$$
d_{2i+1}=Q_i^6-1,\qquad d_{2i+2}=(Q_i^6-1)(Q_i^2+1),\qquad
X_j=2^{j+1}d_j .
$$

A single infinite Sidon set has $A(X_j)\gg\sqrt{X_j}/\log X_j$ at every
large $j$. The logarithmic step ratios tend alternately to $4/3$ and
$3/2$. The infima of the growth exponent between successive peaks
tend to $3/7$ and $2/5$, respectively.

This is **not** an improvement on the uniform exponent $\sqrt{2}-1$
in [Erdős problem 39](https://www.erdosproblems.com/39). The point
is to have all the peaks in one set. In a nested cyclic group chain
the layers have sizes comparable to $\sqrt{d_j}$ without a log loss.
They alternate between affine lines and ratios of evaluations of monic
quadratics. Projective lines in the coefficient plane control how
many points of the next affine line can be excluded by prior quotients.

## Verification

**Selected checks, not an end-to-end formalization.** Lean verifies
the affine line, the two-evaluation uniqueness argument given the common
ground-field scalar, the projective tag at the old end, and the exclusion
bound for the new line from raw collision data. The integer checks
cover no-carry recovery, the translated suffix estimate and the final
index comparison from spacing and residue windows.

Construction of the field tower, extraction of the scalar by field
intersection, selection and size estimates for the layers, and the
asymptotics remain manuscript proofs.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build SidonPeaks
lake env lean -t0 -DwarningAsError=true papers/sidon-peaks/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-peaks/Audit.lean
lake env leanchecker -v SidonPeaks
lake env leanchecker --fresh -v SidonPeaks
~~~
