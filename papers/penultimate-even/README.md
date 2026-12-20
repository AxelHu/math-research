<!-- 208 algebra -->
# Conics and the penultimate double diagonal space in even degree

Preprint 208 by AxelHu, with Codex. [Paper](paper.pdf) and [TeX source](paper.tex).

## Results

Let $a\ge1$, $m=2a$, $Q=\binom{a+2}{2}$ and $q=Q-1$. On a general smooth plane curve of degree $e\ge a+4$, over an algebraically closed field of arbitrary characteristic, all symmetric sections of degree $m$ in $q$ inputs with double vanishing on every pairwise diagonal come from the plane. Their dimension is

$$
\binom{a+5}{5}.
$$

With $W$ the space of quadratic forms on line equations, the plane space is $\Gamma^a W$, the symmetric invariants in $W^{\otimes a}$. Smooth dual conics give a spanning family of evaluation determinants of rank-two bundles. At $e=a+3$, every smooth curve has dimension $2^Q-1$.

For the ternary rank-two Jacobian coefficient scheme in characteristic zero, take common factor degree $e$ even and inner pencil degree $d$, with $e\ge2d+8$. Then $a=e/2+d$ and the formula gives the **actual transverse coefficient** $H_{Q-1}$. In the first case $(e,d)=(10,1)$ it gives $H_{27}=462$ and the [last layer](../exterior-lifting/paper.pdf) is $H_{28}=1$.

The proof uses [the component description](../pencil-components/paper.pdf), [the bicanonical comparison](../plane-traces/paper.pdf), [graph exchanges](../line-arrangement-cutoff/paper.pdf), [the clique calculation](../plane-diagonals/paper.pdf) and [exterior lifting](../exterior-lifting/paper.pdf). The [preceding two-line argument](../even-cotangent-top/paper.pdf) concerns a different parity and the last degree.

## Verification

From this directory run `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. The scripts use only Python 3.10 or newer and the standard library. Run from the repository root.

~~~sh
python3 -B tools/check_penultimate_graphs.py
python3 -B tools/check_penultimate_sextic.py
python3 -B tools/check_penultimate_decic.py
~~~

The [first script](../../tools/check_penultimate_graphs.py) checks all deletions and relabelings in the seven-graph table. The table itself is included in Section 5.

~~~text
7 graphs, 21 deletions, 11 degree failures, 9 relabelings, 1 six-cycle
~~~

The two smooth-curve checks in Section 9 are optional. The [sextic](../../tools/check_penultimate_sextic.py) verifies a quotient dimension by forming the square relations and computing their rank modulo 1009. The [decic](../../tools/check_penultimate_decic.py) evaluates 462 bundles on 462 sets of 27 points on the Fermat curve. It removes the common quintic columns and also checks nine entries directly as 54 by 54 determinants. The decic calculation takes longer than the other two checks.

~~~text
36 blocks, 11628 columns, 26520 rows, rank 11607, quotient 21
462 windows on 489 points
462 point sets, 462 bundles, determinant 759 modulo 1009
~~~

## Lean coverage

The [Lean library](../../formal/PenultimateEven.lean) proves the finite single-line support argument in Sections 3–5 for $a\ge 2$, including the order comparison on permutations, the projection to seven vertices and the deletion table. Its geometric input is the vanishing of prescribed orders on closed walks. The paper derives that input from center-swap ratios and proves the passage from sections to graphs, the determinant construction, the boundary formula and the transverse application.

See [scope and verification commands](Lean.md), [theorem statements](Statement.lean) and [axiom audit](Audit.lean).
