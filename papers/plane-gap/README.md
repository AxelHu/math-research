<!-- 282 geometry -->
# The optimal half bound in the plane and nonlinear projections of products

AxelHu, with Codex · Preprint 282 · [PDF](paper.pdf) · [TeX](paper.tex)

For the holomorphic systems with a nonreal periodic multiplier and reference laws of [Preprint 260](../holomorphic-spectra/paper.pdf), the excess of the stationary optimization is strictly less than $1/2$. At every order $0<q<1$ the supremum over systems and reference laws equals $1/2$. Theorem 1.1 gives the upper envelope at each position in the strict interval as a function of the maximum allowed map entropy per unit contraction. Theorem 1.2 identifies the least cost at high rates.

Theorem 1.3 concerns a one-parameter family $\phi(u,x,y)$ of plane-valued maps satisfying local regularity assumptions. Take two independent planar variables. The first has a self-similar law of dimension $s\ge1$ whose orthogonal parts generate a group containing all rotations in its closure. The second can have any compactly supported exact dimensional law of dimension $t$. Assume $D_x\phi$ and $D_{x,y}(\phi,\partial_u\phi)$ are invertible almost everywhere. Then the image law has exact dimension $\min(2,s+t)$ for almost every parameter. The first system can have exact overlaps, reflections and unequal ratios.

## Lean scope

The [library](../../formal/PlaneGap.lean) proves probability estimates from Sections 3 and 4.2. The [statements](Statement.lean) cover selected posterior information, variance under random translations, branching costs and simultaneous bounds for stopped reports. [Lean.md](Lean.md) explains the interfaces, including the logarithm convention. The geometry of the reports, the rotation argument, Kakeya input, scale limits, dimension formula and optimization are paper proofs.

## Verification

From the repository root, use the pinned Lean environment and Python 3 with assertions enabled.

```sh
lake build PlaneGap
lake env lean -j1 -t0 -DwarningAsError=true papers/plane-gap/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/plane-gap/Audit.lean
lake env leanchecker -v PlaneGap
python3 -B papers/plane-gap/checks/selected.py
python3 -B papers/plane-gap/checks/stopped.py
python3 -B papers/plane-gap/checks/parameters.py
```

The [audit](Audit.lean) checks declarations in all 35 library modules. It allows propositional extensionality, classical choice and quotient soundness. [Finite checks](checks/README.md) cover the information and variance bounds, stopped reports, optimization and nonlinear rank conditions.
