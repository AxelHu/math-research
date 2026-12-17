<!-- 157 geometry -->
# Absolute continuity in every rank from irreducible rotations

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TangentBands.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let $G$ denote the closed rotation group of a finite similarity system,
and assume $[G^\circ,G^\circ]$ acts irreducibly on the span. No
transitivity hypothesis on the sphere or any Grassmannian is needed.
For a self-similar probability of dimension $s>k$, every
$C^{1,\alpha}$ submersion to $\mathbb{R}^k$ near its support gives a
measure equivalent to Lebesgue measure on the image, with conditional
probabilities of exact dimension $s-k$ almost everywhere. There is
also a set version, including typical fibre dimension and a uniform
positive lower bound on the volume of orthogonal projections.

The key is a common deletion for an entire compact family of projections.
This makes it possible to let a supplementary row depend on the frequency.
A thin slab is handled by induction on the target dimension.
See also the [projection dimension input](../orbit-images) and
[the band criterion and pinned distances](../rotation-bands).

## Verification

The proof is in the manuscript. Lean checks selected components:
perturbing a block reading while holding the true past fixed, inverse
label weighting, descent of the dimension and invariant-subspace
conditions, the normalized transverse-row estimate, the dyadic sum,
and real and complex weighted Schur bounds. It does not formalize
the entropy, Lie group or Fourier analysis end to end.

From the repository root:

```sh
lake build TangentBands
lake env lean -t0 -DwarningAsError=true papers/tangent-bands/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/tangent-bands/Audit.lean
lake env leanchecker -v TangentBands
lake env leanchecker --fresh -v TangentBands
```
