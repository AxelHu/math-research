# Lean proofs for the single-line argument of preprint 208

The [library](../../formal/PenultimateEven.lean) proves the finite support argument of Sections 3–5. It uses the definitions for the graphs of [preprint 196](../line-arrangement-cutoff/) and the clique and cut lemmas of [preprint 198](../plane-diagonals/).

In [Statement.lean](Statement.lean), $t$ denotes the paper's $a$, and the function $a$ records the free-input counts $\alpha_i$. Thus $e=t+h+4$, $2q=t(t+3)$, and edges denote omitted nodes. The first example starts with a nonempty family, the degree bounds, the total corrected degree, the number of possible deletions in each exchange, and a condition on orders at triples of concurrent lines. For $t\ge2$ it produces a supported graph and an empty line with exactly $t+1$ inserted nodes. The second example derives the triangle test directly from the vanishing of orders on closed walks.

## Proof structure

- [Reduction.lean](../../formal/PenultimateEven/Reduction.lean) computes the surplus $(h-j+1)(h-j+4)$ at a clique of size $j$. It freezes $h$ vertices and reduces, in the absence of a saturated line, to the family defined in [Four.lean](../../formal/PenultimateEven/Four.lean). A vertex of maximum degree among the empty ones has only degree-three neighbors.
- [Center.lean](../../formal/PenultimateEven/Center.lean) collects neighbors at one of these low vertices and forces a universal center. All residual labels vanish.
- [Walks.lean](../../formal/PenultimateEven/Walks.lean) builds an integer potential on each component from the zero order on every closed walk. [Labels.lean](../../formal/PenultimateEven/Labels.lean) constructs the nonempty fibers of actual permutations with three marked lines and the bijection comparing two swaps through a common labeling.
- [Orders.lean](../../formal/PenultimateEven/Orders.lean) proves the order identities by summing over finite sets and derives triangle closure. Integer sums avoid division by the number of labelings. [Blocks.lean](../../formal/PenultimateEven/Blocks.lean) applies this rigidity to every universal center and extracts two disjoint triangles.
- [Attach.lean](../../formal/PenultimateEven/Attach.lean) proves that exterior attachments can be moved to a common internal vertex of our choice. [Projection.lean](../../formal/PenultimateEven/Projection.lean) transports the lower bound, exchange property and triangle closure to seven internal vertices. Numberings are part of the witnesses, so the family need not be invariant under permutations.
- [Seven.lean](../../formal/PenultimateEven/Seven.lean) checks the seven rows and their deletion alternatives by kernel reduction. It excludes the graph consisting of a center and two triangles. [Seed.lean](../../formal/PenultimateEven/Seed.lean) constructs the initial seven labels and obtains the contradiction.
- [SingleLine.lean](../../formal/PenultimateEven/SingleLine.lean) combines these results in `single_line` and counts the inserted nodes in `block_size`. The final theorem `CenterOrders.support` in [Walks.lean](../../formal/PenultimateEven/Walks.lean) applies this to the order test on permutations.

## Geometric input

The extra hypothesis `CenterOrders.WalkInput` is used in the contradiction argument. Every free-input count has vanished, all edges incident to the frozen clique are present, and a vertex of the remaining graph is universal. Number its center by $0$ and its leaves by a finite type $\iota$. A labeling is a permutation of `Option ι` with `none` denoting the center. Mark three actual labels. When the marks occupy $0,j,k$, swapping the center with another leaf $i$ contributes

$$
w(i;j,k)=(s_{ij}+s_{ik})(1+s_{jk}),
$$

where $s$ is the indicator of a missing edge in the leaf graph. The reverse move contributes the negative. The hypothesis asks that, for a choice of three marks, these increments add to zero on each closed walk made from the indicated steps and their reverses. The library derives the comparison

$$
c_{jk}+d\,w(i;j,k)=c_{ik}+d\,w(j;i,k)
$$

by summing the potentials over labelings. Here $d$ is the positive size of a fiber. The argument does not require the graph of these steps to be connected.

The paper supplies the center-swap ratios and the geometric proof that the bracket order on every closed walk is zero. It also supplies the passage from sections to graphs, the line-removal maps, the determinants, specialization, the bicanonical boundary and the transverse application.

## Verification

With `PenultimateEven` registered as a Lean library under `formal` and the repository's pinned toolchain, run

~~~sh
lake build PenultimateEven
lake env lean -j1 -t0 -DwarningAsError=true papers/penultimate-even/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/penultimate-even/Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v PenultimateEven
~~~

The [audit](Audit.lean) checks every declaration in the thirteen modules and traverses its dependencies. It rejects unsafe declarations, additional axioms and any change in the number of modules. The Python table check in the paper is independent of the Lean proofs.
