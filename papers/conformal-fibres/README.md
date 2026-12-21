<!-- 300 geometry -->
# Conditional supports and critical slices of nonlinear conformal measures

AxelHu, with Codex · Preprint 300 · [PDF](paper.pdf) · [TeX](paper.tex)

Let a conformal system satisfy the hypotheses of Section 1. In particular, no common injective analytic conformal coordinate on the domain turns all the maps into similarities. Work in the intrinsic coordinates of Preprint 292. Write $s$ for the dimension of a positive Hölder law and $D$ for the Hausdorff dimension of its support $\Lambda$. Overlaps are allowed.

* For a Lipschitz observation into $\mathbb R^q$, with $q<s$, assume $C^{1,\gamma}$ submersion charts on a relatively open full-mass set $R$. The image law is equivalent to Lebesgue measure on $F(R)$. The conditional law at almost every output $y$ is exact dimensional of dimension $s-q$. Its support is exactly $\overline{R\cap F^{-1}(y)}$.
* The geometric fibre and every nonempty relatively open piece of the conditional support have Hausdorff, packing and both box dimensions $D-q$. When all points are regular the conditional support fills the fibre almost surely.
* Analytic observations of any target dimension admit a decomposition by generic rank on each component of the intrinsic domain. When each occurring rank is less than $s$, Theorem 1.2 gives the corresponding conditional support, the two dimension formulas and an $L^p$ density on each rank image for some $p>1$.
* In smoothness $\beta=\ell+\alpha$, $0<\alpha\le1$, the rank-at-most-$r$ part of a typical fibre has upper box dimension at most $D-r-\beta(q-r)$ for $r<q$. Every positive bound here is attained by the part missed by the conditional support on a set of positive output probability, on every strongly separated system in this class. The same observation works for all positive Hölder laws with $s>q$. At $r=0$ and $D=\beta q$ Section 6.4 distinguishes $q<s<D$ from $s=D$.

The analytic input is the joint small-ball theorem for inverse directions and scale in *Derivatives and Fourier decay for nonlinear conformal systems with overlaps* (Preprint 292), with its geometric and relative slab bounds. The single-variable localization and the moment argument are proved in Section 2. The proofs of the support and dimension conclusions use ideas from *Nonlinear projections and the two dimensions of self-similar fibres* (Preprint 261).

## Lean scope

The [library](../../formal/ConformalFibres.lean) imports Mathlib. The [statement file](Statement.lean) gives the main interfaces. These are general measure statements and use no other paper's formal modules. In the Lean dimension formulas, $d$ or the variable named `D` denotes the **output dimension** and the pair of exponents $p,p'$ is Hölder conjugate.

* `ChartBounds.image_equivalence` and `ChartBounds.support_formula` give the measure equivalence and the support of Mathlib's `condDistrib`. The analytic input is a normalized density on each regular cylinder, with an $L^p$ bound uniform below any fixed chart cylinder after multiplying by the reference volume to the power $1/p'$. The ball radius used here is the image diameter. The proof constructs shrinking descendants, applies Hölder's inequality and the density theorem, and takes one countable basis for all source open sets.
* `conditional_exact_dimension` proves convergence of the log ball mass divided by log radius to $s-d$ on a regular chart. It takes the source and reference dimensions, scaled density estimates on finite stopped covers, and finite geometric covers as inputs. It derives absolute continuity of the output, transfers exact dimension by differentiation and proves both bounds for the actual conditional probabilities. The result allows distinct source and output scales whose logarithms are asymptotic to the specified geometric scale.
* `support_lower_by_source_dimensions` transfers the local Hausdorff lower bound from a sequence of higher-dimensional **source** laws. Each local test map can have its own exponent and norm constants. The theorem obtains the conditional lower ball exponent on the test fibres from the cut estimates and uses only the lower metric bound for the chart embeddings. The codings for the original and test laws may differ.

### Relating the hypotheses to Section 3

Use the compact source $\Lambda$, the continuous coding on the full shift and Lebesgue reference measure in $\mathbb R^q$. In `ChartBounds`, enumerate regular code cylinders and use their exact normalized output densities. The diameter is $O(d_w)$, so the bound in (3.1) suffices. For `StopLevel` use the stopped words at $2^{-j}$ with their original probabilities. Their compact images can overlap. For a word $w$ take its open $2\cdot2^{-j}$ neighbourhood $E_w$ in the source. It contains each radius-$2^{-j}$ ball centred on the image and lies within distance $C2^{-j}$ of each such centre. In `CutBounds` the output radius can be any fixed sufficiently large multiple of $2^{-j}$. For `BallCover` take a maximal $2^{-j}/8$-separated net in the compact source and the open $2^{-j}/2$ balls. Packing gives bounded multiplicity and bounded total mass. For a centre within $2^{-j}/8$ of the sampled point the corresponding open ball contains the inner ball of radius $2^{-j}/4$ and lies in the outer closed ball of radius $2^{-j}$. Lipschitz continuity gives a containing output ball with radius a fixed multiple of $2^{-j}$.

The lower local dimension proof in Lean uses another short form of the posterior estimate in Section 3.2. With full density $h$ and posterior $\kappa_y$, the set of $y$ where $h(y)\kappa_y(E_w)\ge M\sigma(E_w)$ has volume at most $1/M$ by integration. Its probability for a point sampled inside its own stopped word is at most $C(2^{qj}/M)^{1/p'}$ by Hölder. Charge each word only its original code mass. With $M=2^{(q+\epsilon)j}$ the bound is summable. This avoids counting intersections of source images. The reverse bound uses the finite open cover just described.

The concrete conformal construction of these inputs, Fourier and moment estimates, Feng–Hu exact dimensionality, countable mixture of local exact-dimensional laws, the high-dimensional source construction, geometric upper box estimate, analytic rank decomposition and both sharpness constructions remain paper proofs. The formal results above do not assert a complete formalization of the three theorems.

## Verification

From a repository root with the library registered and the pinned Mathlib toolchain, run

```sh
lake build ConformalFibres
lake env lean -j1 -t0 -DwarningAsError=true papers/conformal-fibres/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/conformal-fibres/Audit.lean
lake env leanchecker -v ConformalFibres
python3 -I -B -O papers/conformal-fibres/checks/check.py
```

[Audit.lean](Audit.lean) checks all 23 modules, including the entry module, and allows only the three standard axioms. The [finite checks](checks/check.py) use Python's standard library to verify the exact planar constants, seven generations of central exits, ternary cube adjacency and digit bijections, and two posterior estimates on a finite overlapping code model. They do not supply any limiting argument.
