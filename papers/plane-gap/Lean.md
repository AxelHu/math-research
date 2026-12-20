# Selected information in plane projections

The **PlaneGap** library accompanies *The optimal half bound in the plane and nonlinear projections of products*. It proves the probability estimates used in Sections 3 and 4.2. [Statement.lean](Statement.lean) restates four results in ordinary sums, probability weights and integrals. All logarithms in Lean are natural. Convert information to bits by dividing by $\ln 2$ and variances by $(\ln 2)^2$.

## Selected information on a finite law

**SelectedInformation.selected_posterior** gives the estimate in Lemma 3.1 for a finite sample space and nested finite observations. If an event has probability $p>0$, let $L_j$ be the log posterior of the event at level $j$. Under the conditional law on that event, for predictable weights $w_j\in[0,1]$ and ordered disjoint half-open intervals $I$ the result is
\[
 \sum_I \mathbb E\left(\sum_{j\in I}w_j(L_{j+1}-L_j)\right)^2
       \le 160/\sqrt p .
\]
The original law may have zero weights. Intervals may have gaps. The proof constructs the conditional law, handles cells on which the event disappears, proves the reciprocal-posterior supermartingale inequality and controls both complementary sums using the square-root potential.

**SelectedInformation.translated_information** proves the variance estimate in Lemma 3.2 for a sum of independent finite letters mapped into a measurable additive abelian group. The letters may have different positive probabilities $p_i(a)$. The group carries a translation-invariant probability measure, and the observable partitions are nested, finite and measurable. For any disjoint groups of refinements with deterministic weights in $[0,1]$, write $S_j$ for the selected information averaged over the common origin at a fixed sample. Then
\[
                  \sum_j\operatorname{Var} S_j
                  \le160\sum_i\sum_a\sqrt{p_i(a)} .
\]
The proof includes a coordinate-exchange proof of the Efron–Stein inequality and the exact product law conditional on one letter. The shift that compensates for a change of that letter is computed explicitly. The origin integral reduces exactly to the distribution of the finite record of all observations up to the final level. **Shift.translated_variance** also averages over an independent finite choice of refinements, masks and endpoints.

For the planar grids in the paper one may take a torus of integer side longer than each coordinate span of the finite support plus two. Up to any fixed depth, reducing cell indices modulo this period identifies no distinct occupied cells at nonnegative levels. Averaging over the larger square gives the same information average as over a unit square since integer translations only relabel cells. The choice of torus and the realization of rotated grids on it are geometric identifications made here.

## A family of targets

**SelectedInformation.allowed_children** proves the exponential sum bound of Section 3.3 from the number of allowed child labels in each selected parent. The unselected levels carry no charge. **Shift.translated_tests** averages this estimate over origins and an independent finite rule. It allows an arbitrary nonempty type of targets, possibly infinite, and a different choice in each coarse cell. The conditional estimate uses the full original cell mass. Failing cells admit witnesses, so there is no requirement that a supremum over targets be attained.

## Information at stopping times

**StoppedInformation.visible_submeasure** isolates the finite probability argument in Proposition 4.2. On a finite sample space, the current history $H_j$ can already be nontrivial at time zero. Histories refine one another. A report $Y_j$ need only be determined by $H_{j+1}$. Write $J_j$ for its conditional information given $H_j$. Assume a conditional entropy lower bound $d$ on each history and $|d-J_j|\le H$. Given any choice of one target per coarse cell, at most $M_j$ reports in each history are allowed by the union of the chosen targets.

For $0<\varepsilon\le 2H$ and $L>0$ the proof produces a single restriction of mass at least
\[
         1-\exp(-n\varepsilon^2/(4H^2))-\prod_{j<n} M_j/L .
\]
On it every target in every coarse cell $Q$ has mass at most
$L\exp(-n(d-\varepsilon))\,\mathbb P(Q)$. The library proves the exponential moment inequality, the lower tail, the conditional reciprocal-probability estimate and the simultaneous restriction. Taking $L=\exp(\xi n)\prod M_j$ gives an exponentially small second loss for $\xi>0$.

In the application, the histories are stopped words and the reports are projected grid cells of their terminal translations. The bound can first be applied to a fixed finite list of targets by partitioning paths according to the histories and membership in these targets. For a general family, first select one violating target per failing coarse cell, then use this finite partition for that choice. The high-information event is common to all choices. The ambient infinite coding space, verification of the geometric child counts, the directional entropy estimate from rotations, the Kakeya theorem and the limiting dimension and excess theorems are treated in the paper.

## Checking the library

From the repository root, with the existing mathlib environment, run

```sh
export LEAN_NUM_THREADS=1
lake build PlaneGap
lake env lean -j1 -t0 -DwarningAsError=true papers/plane-gap/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/plane-gap/Audit.lean
lake env leanchecker -v PlaneGap
```

[Audit.lean](Audit.lean) checks every local declaration in all 35 modules, including generated constants. It rejects unsafe declarations and new axioms, and restricts transitive axiom dependencies to **propext**, **Classical.choice** and **Quot.sound**.
