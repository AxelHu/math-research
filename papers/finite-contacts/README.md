<!-- 320 probability -->
# Finite first contacts at a periodic critical barrier for branching random walk

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/FiniteContacts.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

## What is simultaneous?

A branching random walk is killed when it crosses a deterministic upper barrier. In the periodic critical family of [Preprint 315](../barrier-fronts/README.md), increasing the decisive parameter lowers the barrier. A switch means following an admissible prefix and respecting a strictly lower barrier at every subsequent generation.

**Theorem 1.1** puts the tree first in the order of quantifiers. On one event of probability one, every surviving parameter in the open region admits a switch, for every finite nonnegative initial segment. In any actual subtree whose largest feasible parameter is interior, every optimal ray has a first equality with its wall. The set of those first contacts is finite. The theorem asserts existence of a switching ray and leaves open the behavior of a specified surviving ray.

**Corollary 1.2** gives the positive population front for all those choices on the same tree. For the simplest family
$G_c(t)=At^{1/3}(1-c/(\log t)^2)$,
this selects the correction $1+\sqrt{1-c}$ for every surviving $c<1$.

The offspring number has finite mean. The distinguished child law weights each child by the exponential of minus its displacement. This law has total mass one, mean displacement zero, positive variance, and finite third moment of the sum of the absolute displacement and the log family size. Siblings may have the same displacement, family sizes can be unbounded and steps can be lattice. The result concerns the precise formula after the initial segment. It leaves the endpoint of zero decisive eigenvalue and weaker moment assumptions open. For an inserted root the probability-one statement is for each fixed starting position. The simultaneous assertion is for actual vertices.

## How to read the proof

- Section 2 uses the exact one-particle comparison and the least width from [Preprint 316](../barrier-phase/README.md). It proves uniformity over compact parameter intervals and controls the change in the width. The second part of Lemma 2.2 handles a ray with strict inequalities throughout, even if another ray touches.
- Proposition 3.1 averages the endpoint of a centered walk over a window of times. It gives one set of good scales for every allowed offset, with a constraint on the intermediate path and the full family marks.
- Lemma 4.1 brings the distinguished path into the middle while requiring all the unselected siblings to fail. The proof averages over their joint law with the selected child.
- Proposition 5.1 forces a unique surviving prefix that determines an interior optimum. The two end pieces are stopped from opposite ends. A first crossing into the gap between two walls makes the counted events disjoint across terminal times.
- Section 6 integrates over the parameter. A single first contact bounds the sum of the probabilities of unique prefixes over overlapping generation windows. A second comparison starts from the random optimum and uses conditional independence only after reducing to tests at history-measurable or deterministic parameters.

## A separate walk estimate

Theorem A.1 and Appendix B give necessary and sufficient exceptional-set thresholds for the walk estimate at blockwise comparable widths. Only finite second moments are needed in this part. With $w=n^{1/3}$ and radius comparable to $(\log w)^p/w^2$, the threshold for a set of natural density one is $p>0$ over all laws and $p\ge0$ over nonlattice laws. A finite sum of $1/n$ over the exceptional integers requires $p>1$ in both classes. Nonlattice excludes support on any translate of a lattice.

Even for the wider intervals in the branching argument a bounded nonlattice walk can miss all candidate times on a subsequence. The examples concern the walk estimate alone. The branching theorem needs only the weighted exceptional-set bound of Proposition 3.1.

## Dependencies

The bibliography links to fixed versions of Preprints 315 and 316. The tree result uses the survival test, the one-particle asymptotics and the simultaneous two-front theorem of 315, and the least-width and finite-horizon results of 316. The moving-interval estimates and their examples are proved here.

## Verification

The six Lean modules including the root cover the following parts of Section 6 for a specified root.

- `paths_compact` and `Wall.from_one_contact` use compactness of the space of rays and the two subtree implications at the levels' price lists. One contact at an interior optimum forces a finite first-contact cutset and a switch. Distinct first-contact cylinders are disjoint and there is a common upper bound on their times.
- `Wall.Replacement.locate` and `Wall.replacement_disjoint` give the location and disjointness statements for the prefix replacement, including ties. `Wall.Optimal.near_candidates` and `far_candidates` give the pathwise alternatives when the optimum is not touched.
- `ae_cutset_and_switch` starts with the three integrated estimates for a high prefix, the last high vertex and the bad event, and the stated growth, measurability and subtree inputs. The proof sums the probabilities of first contacts, handles overlapping windows and the geometric sum, excludes the event of an untouched optimum and obtains the cutset and switch assertions on a single event of probability one.

The paper supplies the estimates and their probabilistic interpretation from the branching law, measurability and finite-history conditioning, the extension to all actual vertices and the population result. The short-window estimates and sharp exceptional-set criteria are also paper proofs.

From the repository root with the pinned Lean 4.29.0 toolchain, run

~~~sh
lake build FiniteContacts
lake env lean -t0 -DwarningAsError=true papers/finite-contacts/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/finite-contacts/Audit.lean
lake env leanchecker -v FiniteContacts
lake env leanchecker -v --fresh FiniteContacts
~~~

Run pdfLaTeX three times in the paper directory to resolve cross-references.
