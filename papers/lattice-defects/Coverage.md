# Lean coverage of the bulk defect estimate

[Statements](Statement.lean) · [Audit](Audit.lean) · [Library entry](../../formal/LatticeDefects.lean)

The Lean 4.29.0 library `LatticeDefects` formalizes the counting and transfer argument in Section 6. The main results are conditional on the inputs listed below. The proofs use the actual norm on `UnitAddCircle`, integer lattice sites, finite sets of marks and loss anchors, and the normalization of the finite orbit inequality in [ReturnEntropy](../return-entropy/README.md).

## Main statements

Fix $0<\sigma<1$, integers $p\ge2$, $q\ge1$, and $u>0$ with $pu\le1/2$. Put $Q_N(c)=c+[-N,N]^2$ in the integer lattice. For a two-sided array with east and north steps given by multiplication by $p,q$, mark the sites $a$ with $\lVert z(a)\rVert\ge u$.

1. `near_quadratic` in [Density.lean](../../formal/LatticeDefects/Density.lean) gives a positive constant $a$ such that for every array satisfying `Packing`, every marked center $c$, and every integer $N\ge1$, the number of marks in $Q_N(c)$ is at least $aN^{2-\sigma}$. The constant is chosen before the array, center and radius. The arithmetic hypothesis is `FarLaw`. The variant `near_quadratic_of_polygons` uses `PolygonData`.
2. `DenseAt.raise_threshold` in [Threshold.lean](../../formal/LatticeDefects/Threshold.lean) gives the same conclusion at any fixed threshold $v\ge u$ with $pv\le1/2$, at centers marked at threshold $v$. Packing is required only at $u$.
3. `Model.cost` in [Cost.lean](../../formal/LatticeDefects/Cost.lean) gives $N_0$ and $d>0$ such that, for every configuration in a specified closed observation event and every $N\ge N_0$, the number of distinct loss anchors in $Q_N(0)$ is at least $dN^{2-\sigma}$. A site contributes once even if several tests fail. `Model.cost_of_density` starts directly from the marked-array conclusion, and `DenseAt.losses` in [Transfer.lean](../../formal/LatticeDefects/Transfer.lean) also accepts finite loss sets indexed by shape and site.

The paper allows any $\delta>0$. The formal statements use $0<\sigma<1$, which covers that range by taking $\sigma\le\delta$ and weakening the exponent at radii at least one.

## Explicit inputs and their status

**Geometry.** For fixed positive integers $B<P$, `Packing z u B P` requires the following single generation at every marked center and every $K\ge1$. Inside $Q_{BK}(c)$ there are $P$ pairwise disjoint radius-$K$ squares with marked centers. In the paper this comes from the last packing step in the proof of [preprint 236](../bounded-remainder/README.md), Section 2, Lemma 2. The count of individual points in that lemma's statement alone does not supply the disjoint squares. The geometric construction is a written input. There is no Lean import of `BoundedRemainder`.

**Arithmetic.** `FarLaw p q σ` requires that for every $\sigma\le\gamma<1$ some $C>0$ satisfies `ReturnEntropy.squareLaw p q σ γ C`. This is the finite orbit estimate in [preprint 224](../return-entropy/README.md), Theorem 4. The alternate input `PolygonData p q σ` asks for `ReturnEntropy.Parameters` and `polygonEstimates` for each such $\gamma$. The library imports [ReturnEntropy.Certificate](../../formal/ReturnEntropy/Certificate.lean) and applies its proved `Parameters.square_of_bands` in `PolygonData.farLaw`. The arithmetic construction of those parameters and orbit estimates remains a paper input. The integer-rectangle comparison in Section 6.1 is not a premise of the marked-array bound.

**Compact model.** `Model` in [Compact.lean](../../formal/LatticeDefects/Compact.lean) consists of continuous lattice shifts with their action laws, a continuous circle observation giving a two-sided orbit under the shifts, and a clopen loss event. The cost theorem assumes compactness, finiteness of the set `neutral` where the full circle profile vanishes, and inclusion of the loss-free configurations `perfect` in `neutral`. The closed forbidden observation must be disjoint from `perfect`. The theorem also assumes the same packing data work for every profile.

For the paper, take the whole-plane symbolic space, the circle observation $M\pi_{0,0}$ and the union of local losses anchored at the origin. The verification of this model, including continuity of the coding, finiteness of the zero profiles from the denominator permutations, and the choice of $M$ from the maximizing phases, remains on paper. The passage from an extendible finite free square to a centered integer-radius subsquare also remains on paper. Choose the radius a fixed fraction of the distance to the edges, leaving the maximum shape extent as a margin. Every loss anchor in the smaller square then corresponds to at least one fully contained failed window.

## What is proved between these inputs and the conclusions

- [Orbit.lean](../../formal/LatticeDefects/Orbit.lean) identifies a centered sum with the exact `ReturnEntropy.orbitMean` at its southwest corner. A no-wrap equality for small circle representatives gives the row estimate by summing $2\lVert z(a)\rVert^2\le\lVert z(a+e_1)\rVert^2+\mathbf1_{\{a\ \mathrm{marked}\}}$. Only one column can remain unmatched.
- [Packing.lean](../../formal/LatticeDefects/Packing.lean) counts all $(K+1)^2$ sites in each southwest quarter. The test height is $(1+\log(pq)-\log u)K$, a convenient uniform upper bound for the required height. The disjoint-union induction gives $P^j(K+1)^2$ contributions at radius $B^jK$.
- [Scale.lean](../../formal/LatticeDefects/Scale.lean) chooses $\gamma$ with $B^2<PB^\gamma$, then a generation $j$ large enough to absorb the boundary term uniformly in $K$. `drop_edge` removes the additive column using the marked center at small radii. [Density.lean](../../formal/LatticeDefects/Density.lean) takes $K=\lfloor N/B^j\rfloor$ at large radii and applies the upstream orbit inequality.
- [Threshold.lean](../../formal/LatticeDefects/Threshold.lean) advances each mark at most $d$ steps east whenever $v\le p^d u$. The enlarged target radius is $n+d$ and the multiplicity is bounded by $d+1$.
- [Compact.lean](../../formal/LatticeDefects/Compact.lean) derives two uniform witness radii by compactness. The first detects a nearby loss at forbidden observations, marks and nonperfect zero profiles. If this local test changes at a neighboring site, a strictly marked witness occurs in a uniformly bounded neighborhood. A nonzero point must escape the small closed arc under eastward multiplication.
- [Transfer.lean](../../formal/LatticeDefects/Transfer.lean) propagates the local test across the entire inner square in the absence of nearby marks. In the other case a nearby mark supplies the dense subsquare. A loss can account for at most $(2R+1)^2$ sites at witness radius $R$. [Cost.lean](../../formal/LatticeDefects/Cost.lean) implements this argument with the actual finite anchor sets and removes the fixed padding for all large radii.

The other sections, the reweighting corollary, and the equivalence with integer rectangles are outside this formalization. The audit scans the nine modules under `LatticeDefects` and checks their transitive axioms. It does not certify the written inputs.
