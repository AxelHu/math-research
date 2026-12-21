<!-- 326 geometry -->
# A coarea formula for separated nonlinear conformal sets

AxelHu, with Codex · Preprint 326 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SliceCoarea.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

The manuscript identifies a single coefficient for the Hausdorff measures of typical fibres of smooth observations, including maps with critical points. It also gives a local criterion for the coefficient to be nonzero, an implication for positive-rank critical images, and a sufficient condition for infinite packing measure on every set of positive conditional mass.

## Formal scope

[Statement.lean](Statement.lean) restates the main conditional implication `SliceCoarea.coarea_of_windows` and its infinite-threshold specialization. The source is the compact attractor with its induced metric. The measure in the formal conclusion is Mathlib's Hausdorff measure at exponent `d`, with diameter costs. For almost every target value, the restriction to the entire geometric fibre equals the conditional kernel times the reciprocal of `M`. When `M` is infinite the theorem gives the zero measure without any upper approximation tests.

The entry point handles the regular case. Its external data are as follows.

* The source measure `P` corresponds to the Jacobian times the natural Hausdorff measure. The fibre kernel `m` disintegrates it relative to target volume, with no probability normalization of the individual kernels. The formal proof starts with this kernel.
* The ordered cells form a countable tree basis. Cuts are disjoint covers of shrinking diameter whose cells have small target diameter. In `CutData.size` the product of the diameter cost and the target ball volume is bounded by a fixed multiple of the source cell mass. At scale h this follows in the paper by multiplying a bound of order h to the power d by one of order h to the power r and using the lower mass bound of order h to the power D.
* For each threshold strictly above `M`, the record `UpperTests` supplies a slightly smaller coefficient and approximate upper bounds for a short set and its parent. Their errors are charged to a single summable list over the tree. In Section 3 the differences between successive affine images give these charges. In Section 4.1 approximate the tested set by all cells meeting it at a fixed further depth. The free strict diameter budget also covers a singleton by taking a sufficiently late parent.
* For each reciprocal threshold $K$ strictly above the reciprocal of `M`, every sufficiently late cell must contain a small compact test and a target window. Source mass in that test over the window must exceed the diameter cost times window volume divided by the reciprocal threshold by a positive fraction of the parent mass. This uses only total source and target masses. The normalized affine copies in Section 4.2 supply these inequalities. Section 7 supplies the window hypothesis in the regular case by taking the source measure $P=J_F\mu$, the threshold $b=1/K$ and the open window $V_a$. The argument for a singular component in Section 7 is separate. The formal entry point assumes a disintegration of the entire source measure relative to target volume.

## Proof components

| Modules | Formal conclusions |
| --- | --- |
| `Maximal`, `Upper` | A first-crossing argument turns summable charges into an almost sure negligible error. The small-set and parent estimates absorb that error. |
| `Small` | Upper density bounds on uncentred short sets imply an inequality against Hausdorff measure without a radius conversion factor. |
| `Recurrence`, `Windows` | Excess mass in a window gives a uniform success fraction on source cells. The events may depend on the entire future. Source recurrence and disintegration give fine tests on typical fibres. |
| `Differentiation`, `Cuts`, `Geometry` | Besicovitch differentiation of the kernel and cut covers bound the Hausdorff measure of a geometric fibre on every cell. A disjoint selection passes to arbitrary Borel sets. |
| `Null`, `Selection`, `Fine` | Disjoint selection of near-extremal compact sets omits at most a Hausdorff-null set. Enlarged balls are charged only on the omitted limsup. |
| `Identity`, `Coarea` | Closing the thresholds and taking countable intersections gives equality of measures with one coefficient. |

The existence of the kernel, Fourier estimates, construction of the normalized copies and the two test families for conformal systems are mathematical inputs. The formalization does not prove that these inputs follow from the hypotheses on the iterated function system. The extension over critical points, packing result, and treatment of a singular part of the output are in the manuscript.

## Verification

The Lean root is `SliceCoarea` under `formal/`. The library imports Mathlib and no other local papers. Run `lake build SliceCoarea`, `lake env lean -j1 -DwarningAsError=true papers/slice-coarea/Statement.lean`, the same check on [Audit.lean](Audit.lean), and `lake env leanchecker -v SliceCoarea`. The audit covers every declaration in the library. The paper builds with three passes of pdfLaTeX.
