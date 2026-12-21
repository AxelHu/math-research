<!-- 310 geometry -->
# Sharp critical inverse images on separated conformal sets

AxelHu, with Codex · Preprint 310 · [PDF](paper.pdf) · [TeX](paper.tex)

Let $\Lambda\subset\mathbb R^k$ be the intrinsic attractor of a strongly separated nonlinear conformal system as in Section 1.1, with $D=\dim_{\mathrm H}\Lambda$. Write $\beta=\ell+\alpha>1$ for the smoothness of a $C^{\ell,\alpha}$ observation, $0<\alpha\le1$, and put $e_r=r+\beta(q-r)$.

## Results

* **Simultaneous attainment.** Theorem 1.1 constructs one observation onto the unit $q$-cube. For every rank $r<q$ with $e_r<D$, the rank-$r$ inverse image of any nonempty interior target set $T$ has dimension $D-e_r+\dim_{\rho_r}T$ for Hausdorff and packing dimension. The box formulas hold when the closure stays in the interior. The metric $\rho_r$ uses the usual distance in the first $r$ coordinates and its $1/\beta$ power in the others. Every interior value has a full rank preimage. The same construction works for every positive Hölder law of dimension $s>q$. Almost surely its conditional support consists exactly of the full rank points of the fibre.
* **Local construction.** Theorem 1.2 applies to a positive compact piece of any compactly supported exact-dimensional law of dimension $s>e_r$. It gives all four inverse image formulas on an open box and a weakly continuous disintegration of exact dimension $s-e_r$ at every value there.
* **Positive-rank obstruction.** At $D=e_r$ with $1\le r<q<D$, positive volume of the rank-at-most-$r$ image forces the bound $C h^D(t/h)^r$ for the mass of any affine codimension-$r$ tube of width $t$ in any ball of radius $h$, $0<t\le h\le1$ (Theorem 1.3). For a fixed $C^1$ submersion to $\mathbb R^r$, Corollary 6.2 gives every exponent $r-\varepsilon$ with $0<\varepsilon<r$. Compact patches of $C^1$ submanifolds of codimension $r$ meet $\Lambda$ in Assouad dimension at most $D-r$. Theorem 1.4 constructs a single nonlinear system of each dimension $2<D<k$ excluding positive critical volume at all these equalities.
* **Optimal multiplicities.** At $D=\beta q$ an optional chart in Theorem 1.1 gives between one and $q+1$ **rank-zero** preimages of each interior value. The support conclusion then applies for $q<s<D$. At positive rank, Section 7 constructs a different $D$-regular compact set and a rank-$r$ observation mapping it onto the cube with at most $q+1$ points in each **whole fibre**. For rational $D$ this source can be homogeneous self-similar with strong separation. Whether a nonlinear system can attain positive volume at a positive-rank equality remains open.
* **Every multiplicity occurs densely.** Proposition 7.1 gives local optimality on any compact source admitting arbitrarily fine clopen partitions. In each example, within every open interior subcube, the values with exactly $j$ indicated preimages have Hausdorff and packing dimensions $m=q+1-j$ in the usual metric and $m+(\beta-1)\min(m,q-r)$ in $\rho_r$ (Corollary 7.2). The set attaining $q+1$ is countable and dense. Almost every interior value has just one indicated preimage.

## Mathematical inputs

[Preprint 300, *Conditional supports and critical slices of nonlinear conformal measures*](../conformal-fibres/paper.pdf) supplies the regular observation theorem (Theorem 1.1), the coding and geometric facts in Sections 2.1 and 6.1, the tree extension method in Section 6.3 and the full-dimensional law at the endpoint in Section 6.4. The strict-rank construction here realizes the bounds simultaneously throughout the interior. Its local version is independent of conformal dynamics.

The intrinsic derivative estimates and the non-affine intrinsic branch come from Section 2 of [Preprint 292, *Derivatives and Fourier decay for nonlinear conformal systems with overlaps*](../derivative-decay/paper.pdf). Section 6.1 uses the polynomial estimate in [Ferone, Korobkov and Roviello, Theorem 2.3](https://arxiv.org/pdf/1706.05266v4#page=13), in particular its rank-zero case on vertical sections.

## Lean scope

The integrated repository uses the [SharpCritical library](../../formal/SharpCritical.lean), which imports Mathlib independently of the formal library of Preprint 300.

[Statement.lean](Statement.lean) instantiates `SharpCritical.null_of_plane_packing` for a compact rank patch `K` inside a compact source `E`. The result is null product volume of the patch image. The projection index type may be uncountable. No full rank assumption on the rest of the source and no a priori absolute continuity of either image law are required.

| Lean module | Proved step |
| --- | --- |
| `Slices` | Integrate the vertical bound over a horizontal strip with its actual width. |
| `Cover` | Deduce reverse absolute continuity on the patch by a Besicovitch cover with summably small total mass. |
| `Selection` | Extract a positive compact subpiece on which image volume bounds source mass, using the Hahn decomposition. |
| `Tubes` | Differentiate on the subpiece, recover the deleted mass, and control every translating tube centre at common scales. |
| `Trials` | Conditional success on finite history atoms implies infinitely many hits. A countable family of such tests allows directions depending on the realized point. |
| `Returns` | Use aligned small copies to transfer a local strip estimate to a uniform bound for all tested projections. Exclude tubes with a smaller mass exponent. |
| `Packing` | Count separated points in one projection fibre to force excess tube mass. |
| `Endpoint` | Combine the steps to exclude positive volume on the patch. |

The external hypotheses in the entry point have the following roles.

* The first coordinates of the observation are differentiable and Lipschitz on the patch. The last coordinates have a uniform vertical section volume bound by a constant times the source radius to the power `D - r`. This is the analytic input supplied by the rank-zero polynomial estimate after straightening the first coordinates. The formalization does not derive that result from smoothness.
* Two-sided source ball bounds and the horizontal target volume bound are inputs. Global measurability of the observation may be ensured by extending it as a Borel map outside the chart.
* `ReturnTrials` describes a countable table of finite history tests and a deterministic statement for their hits. Each test has a positive conditional success probability on each atom resolving its past. A suitable test for any given direction and tolerance, on success at a late enough time, supplies a small copy satisfying `CopyAt`. The construction of the rotations and the lower bound on each chosen symbolic suffix are in the paper. For the final packing entry point use only the empty word `c` in (6.5), so the tested maps are the required globally 1-Lipschitz frames `P`. The more general `projection_bound` in `Returns` allows all pairs of a word `c` and a frame `P`, testing `P ∘ T_c / d_c` on the compact source with any continuous extension to the ambient space. Such an extension is obtained by a cutoff on the common neighbourhood. The affine approximation in Section 6.2 gives the intended `CopyAt` bound, taking the angular tolerance smaller than a fixed constant times `δ d_c`.
* The packing hypothesis is a cardinality bound at arbitrarily small radii. A planar subsystem of dimension above `D - r` supplies these finite packings. Establishing pressure, the dimension of the system and the geometry of this subsystem remains in the paper.

The library proves the abstract obstruction on a compact patch. Passing from the normalized tests to all localized tubes by summing over cut cylinders remains in Section 6.2. The geometric return construction, the curved sections in Section 6.3, the conformal example in Section 6.4, the attaining observations in Sections 2–5, the positive comparison, the topological optimality proof and the multiplicity dimensions in Section 7 are paper proofs.

## Verification

From the repository root, with `SharpCritical` registered, run

```sh
lake build SharpCritical
lake env lean -j1 -t0 -DwarningAsError=true papers/sharp-critical/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/sharp-critical/Audit.lean
lake env leanchecker -v SharpCritical
```

The [audit](Audit.lean) covers the imported project namespace. To rebuild the paper, run `pdflatex -interaction=nonstopmode -halt-on-error -file-line-error paper.tex` three times in this directory.
