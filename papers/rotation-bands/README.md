<!-- 155 geometry -->
# Every pinned distance of a self-similar set above dimension one

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PinnedBands.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let a finite self-similar probability in any Euclidean space have dimension $s>1$.
For **every** pin the distance distribution is absolutely continuous, and
its conditional measures on spheres have exact dimension $s-1$ almost
everywhere for this distribution. Every pinned distance set of a
self-similar set above dimension one has positive length.
No separation or arithmetic assumptions, common ratio or restriction on
rotations are needed.

The proof separates two mechanisms. Semisimple rotations allow averaging
over small arcs. For virtually abelian rotations a new separated coordinate
records the calendar of sparse random digits while the remaining digits
supply projection dimension. The paper gives scalar analytic and
higher-rank variants; see [the projection dimension input](../orbit-images)
and [the planar linear counterexamples](../gaussian-pins).

## Verification

The manuscript gives the proof. Lean checks selected
components, not the complete dimension and absolute continuity theorems:
the pin differential and kernel tests, the skew tangent, the lazy walk
energy and iteration, the joint calendar rank and price, coarse and fine
prefix caps, the backward sparse-frequency count, and the weighted
conditional-density and fibre-ball arguments. The projection theorem,
group approximation, Fourier estimates and their geometric applications
remain manuscript arguments.

From the repository root:

```sh
lake build PinnedBands
lake env lean -t0 -DwarningAsError=true papers/rotation-bands/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/rotation-bands/Audit.lean
lake env leanchecker -v PinnedBands
lake env leanchecker --fresh -v PinnedBands
```
