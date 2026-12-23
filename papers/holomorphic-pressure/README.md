<!-- 256 geometry -->
# Distinct products and the dimension of holomorphic attractors

AxelHu, with Codex · Preprint 256 · [Paper](paper.pdf) · [TeX](paper.tex)

See [Chapter 5](https://hexagonmath.org/pdf/2612.06322v1#page=132) of the [unified monograph](../../monographs/exact-overlaps/README.md) for the pressure formula for holomorphic attractors.

**Full set formula in Lean.** The later [AttractorCheck.plane](../cut-overlaps/Attractors.lean) proves all three cases of the planar formula under the no-common-point assumption starting from the maps. See the [main proof](../../formal/CutOverlaps/HistoryVarFinal.lean) and the [guide](../cut-overlaps/Coverage.md). The scope described below refers to the earlier library of this preprint.

Take finitely many holomorphic injections with relatively compact
images in the same plane domain. At length n keep one copy of each
distinct composition X. Let s be the zero of the pressure obtained
from the weights sup_K |X′| raised to the running exponent. All
relations are allowed. A common fixed point in the domain gives a
singleton. Otherwise Theorem 1.1 and the discussion following it
give the Hausdorff, packing and both box dimensions of the attractor K.

| System | Common dimension |
| --- | --- |
| Some product has nonreal derivative at its fixed point | min(2, s) |
| The generators preserve a relatively closed regular real-analytic curve, possibly disconnected | min(1, s) |
| Neither condition holds | A simultaneous change of coordinate gives real homotheties spanning the plane. Optimize the quotient entropy formula in Section 1. |

The seven-map example in Section 1 shows why the last row matters.
Its semigroup is free, and its attractor is an interval times the
middle-thirds Cantor set. Its dimension is 1 + log₃ 2, strictly below log₃ 7.

## Proof

Section 2 treats projective systems. With a nonreal multiplier and
no common fixed point on the sphere, at each sufficiently large
original length we can retain a free subsystem with both properties,
losing only a polynomial factor in the pressure sum. The matrix
selection argument also gives arbitrarily large finite families in
which any nine entries pass the simultaneous selection test and each
eight can be defeated.

Sections 3–8 treat the nonprojective case. Two consecutive powers of
one word supply different directions both for detecting a loss of
entropy and for varying the derivative. The separated subsystem used
in the middle of the argument may itself lie in a line.

Related arguments appear in [Distinct products on the line](../distinct-pressure/paper.pdf),
[Real multipliers](../real-multipliers/paper.pdf) and
[Holomorphic Bernoulli measures](../holomorphic-overlaps/paper.pdf).

## Verification

[ProjectiveMultipliers](../../formal/ProjectiveMultipliers.lean) verifies
matrix statements from Section 2. [Statement.lean](Statement.lean)
gives their signatures. [Audit.lean](Audit.lean) checks every declaration
in the 16 library modules, allowing only `propext`, `Classical.choice`
and `Quot.sound`.

* `prescribed_length` takes multiplicatively compatible sets of matrices
  indexed by length, nonempty at all sufficiently large lengths.
  In a fixed eigenbasis the generated group contains a diagonal
  matrix with eigenvalues z and 1/z, |z| > 1 and z² nonreal, and
  a matrix with all four entries nonzero. At each sufficiently
  large length there is a table of size at most 135. For any
  projectively distinct X, Y one entry h gives a nonreal squared
  trace for Xh and no common eigenline of Xh and Yh.
* `six_real` constructs a nonzero complex matrix B with real
  determinant and real squared traces against six given matrices.
  With the additional hypothesis excluding singular nonzero solutions,
  `six_normalized` gives a determinant-one solution.
  Under the same hypothesis `eight_fail` supplies a pair defeating
  those six entries together with any two more.

The incidence argument producing suitable families of nine, the
genericity of the six-matrix hypothesis, the quantitative sampling
estimate and the dimension results are proved on paper.

From the repository root with its pinned Lean toolchain, run

~~~sh
lake build ProjectiveMultipliers
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-pressure/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/holomorphic-pressure/Audit.lean
lake env leanchecker -v ProjectiveMultipliers
lake env leanchecker --fresh -v ProjectiveMultipliers
~~~
