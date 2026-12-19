<!-- 151 geometry -->
# Linear and real analytic images of self-similar measures

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/OrbitImages.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $X$ be the attractor of a finite similarity system and $\mu$ any
fully supported Bernoulli self-similar law on it. Work in the affine
span. For a real analytic map $F$ on a connected open set $\Omega$
meeting $X$, the image of $\mu|_\Omega$ is exact dimensional and
its dimension is

$$
\min_V \left(\max_{x\in\Omega} \operatorname{rank}(dF_x|_V) + h_V/\chi\right).
$$

Here $V$ ranges over the subspaces with finite orbit under the rotations,
$\chi$ is the mean logarithmic contraction, and $h_V$ is the entropy rate
of the exact affine map of a random word followed by projection with
kernel $V$. No separation, arithmetic condition or connectedness of the
rotation group is assumed.

* Sections 2–8 prove the geometric version, with quotient dimensions
  instead of exact entropies, without using the exact overlap theorem.
  They give the set analogue, a sharp rank test for a projection to work
  for **all** systems with prescribed rotations, and consequences for
  every pinned distance set and radial projection.
* Sections 9–10 use the [exact overlap theorem](https://github.com/AxelHu/exact-overlaps)
  for a finite direct-sum system. They give the finite-word formula
  above and show that fixed contraction ratios allow only countably
  many Hausdorff dimensions of real analytic images, even as rotations
  and translations vary. The measure assertion fixes the weights too.

## Verification

**Selected parts only.** Lean checks the common-subspace concentration
and simultaneous finite tests of Section 7, the linear row recovery,
rank accounting and strict-margin implication of Section 9, and the
finite-certificate, algebraic sublevel and countable-spectrum deductions
from specialization in Section 10. The new group-action module proves
that finite orbits are exactly the points fixed by the identity component
for compact locally connected groups acting continuously on a T₁ space.
It also proves the connected-case reduction of the flag test to maximal
rank on every allowed subspace, using actual linear maps and submodule
intersections. Applying the action theorem to the Grassmannian requires
the separate identification of the action and its continuity.

The geometric and entropy arguments (including exact dimensionality
and the specialization inequality itself) remain manuscript proofs.
The dependency on the exact overlap theorem in Sections 9–10 is a
paper citation, not a Lean import.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build OrbitImages
lake env lean -t0 -DwarningAsError=true papers/orbit-images/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/orbit-images/Audit.lean
lake env leanchecker -v OrbitImages
lake env leanchecker --fresh -v OrbitImages
~~~
