<!-- 284 geometry -->
# Attaining the stationary error in low-order dimensions with mixing sources

AxelHu, with Codex · Preprint 284 · [PDF](paper.pdf) · [TeX](paper.tex)

The order is $0<q<1$ and $c=q/(1-q)$. We compare the grid Rényi dimension $F(c)$ of the coded measure with a stationary optimization $B(c)$ using exact map entropy and a cost on the original spellings.

Let $2\le A<B$ be coprime, $a=\log A/\log B$ and $X=d/(1-a)$. The alphabet is fixed once these numbers and the rotation option are chosen. It has rational coefficients, an attractor with interior and a maximum exact-map entropy per unit contraction of $X$. For any $0<r<1$ and $u>0$ we construct one stationary full-support reference with

$$
F(c)=\max\{dr,d-d(1-(1-a)r)c/u\},\qquad
B(c)=\max\{dr,d-d(1-r)c/u\}.
$$

The reference may have absolute regularity $O(\exp(-\psi(n)))$ for any prescribed $\psi(n)=o(n)$. The interval of strict excess is $(0,u)$. Taking $r=(1-v)/(1-v+av)$ puts the unique maximum at $c=vu$, with value $dav(1-v)/(1-v+av)$.

* These examples attain the sharp bounds in [Preprint 278](../quarter-gap/paper.pdf) on the line and [Preprint 282](../plane-gap/paper.pdf) in the plane with dense rotations. The finite ceilings $X$ obtained here form a dense set. No claim of attainment at every real ceiling is made.
* In all dimensions the same formulas hold with invariant quotient tests. If $5$ divides $B$ the rotations may generate a dense subgroup of $SO(d)$. The construction proves a lower bound on the possible error in higher dimension.
* On these very alphabets equality in the line or dense-rotation plane bound is impossible under the quasi-Bernoulli condition. The general question for other alphabets remains.

## Lean scope

The [library](../../formal/ExactProfiles.lean) has 13 modules, including the root. The [reader](Statement.lean) gives explicit uses of the main formal results.

| Modules | Checked assertions |
|---|---|
| Digits, Walk, Vectors, WalkQuotient | Recovery of high digits with offsets, including inserted low digits in a nonnegative walk. One coordinate choice in a linear quotient works for every walk and tail. |
| Masks, Summation | Restart and discrepancy of floor masks, the prefix count, the total weight over lists of labels and convergence of segment sums. |
| Renewal, Inverse, AutomaticRenewal | A weighted inverse is constructed recursively. The renewal recurrence and a weighted tail budget imply a quantitative bound on the renewal sequence. |
| Curve, Excess, Attainment | The two corner estimates plus convexity, monotonicity and the lower tests determine each curve. From these hypotheses Lean proves the strict interval, unique peak, prescribed location, value and optimal placement. |

The segment geometry, the choice of return probabilities, cutting estimates, stationarity, passage to entropy and dimension, mixing of the spelling process and strict quasi-Bernoulli obstruction use the proofs in the paper. In particular the formal corner assumptions are used as inputs.

## Verification

Run from the repository root using the pinned toolchain.

```sh
lake build ExactProfiles
lake env lean -t0 -j1 -DwarningAsError=true papers/attained-profiles/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/attained-profiles/Audit.lean
lake env leanchecker -v ExactProfiles
python3 -B -O papers/attained-profiles/checks/returns.py
```

The [audit](Audit.lean) traverses the entire library and checks transitive axiom use. The [arithmetic script](checks/returns.py) checks the order of inserted maps, cancellation of rotations, scalar factors and final zero digits for 1,061 planar returns with $A=2$ and $B=5$. This is a finite check of the return construction, independent of the choice of the stationary probability.
