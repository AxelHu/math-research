<!-- 186 probability -->
# Frequencies and sharp multiplicities of optimal tables

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TableFrequencies.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Finite checks](../../tools/check_table_frequencies.py)

For a sorted integer table of total $T$, count one plus the number of positive orders where distinct slopes tie for the maximum subtable score. The active-order results of [paper 165](../coordinate-laws/) reduce the large-$T$ optimum to four entries. A winning table is described by three offsets from the floors of the limiting proportions times $T$. Its last entry enforces the total.

The optimum is attained by **at most seven** sorted tables for every sufficiently large $T$. All multiplicities from one to seven recur with bounded gaps. The complete classification by multiplicity is

| Number of winners | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Winning sets of positive frequency | 8 | 19 | 19 | 21 | 13 | 7 | 2 | 89 |
| Distinct sets up to translation | 1 | 7 | 10 | 15 | 11 | 7 | 2 | 53 |

All eight binary offsets and four additional offsets occur with positive frequency. The only further candidate, $(0,2,0)$, has frequency zero. Whether it occurs infinitely often remains open. Both possible extra sets containing it have translation classes already counted in the table.

Every finite word of winning sets and positions in the three-integer window has a frequency uniform over moving intervals. The formula uses Haar measure on the closed orbit group of the limiting proportions. The proof handles a component contained in a comparison plane by resolving coincident thresholds with the cubic term of a weighted secant average. It makes no rational independence assumption.

## Changes between consecutive totals

[Supplement (PDF)](differences.pdf) · [TeX](differences.tex) · [Exact checks](../../tools/check_table_differences.py)

For all sufficiently large totals, the maximum changes by $-1,0,1$. At a decrease the winner is unique, and adding a unit to its largest entry gives a winner at the next total. There are exactly 33 possible gaps between consecutive decreases, from 13 to 250. Each recurs with bounded gaps. The frequency of decreases lies in $[0.01555985000255942,0.01555985000255944]$ without any rational independence assumption.

The supplement gives the sharp increment intervals for every lag from 1 through 250. A tie between totals four units apart forces a loss of one at the midpoint. The only four-step words with this property are $(-1,0,1,0)$ and $(0,-1,1,0)$. No effective starting total is claimed.

## Verification

Both finite checks run on standard Python 3.11+ with assertions enabled.

~~~sh
python3 -B tools/check_table_frequencies.py
python3 -B tools/check_table_differences.py
~~~

The first script brackets the three turning ratios by rational logarithm bounds. It then checks the threshold separation, the integer orthant cuts and the projected offset classification. The 89 interior orbit witnesses have rationally certified margins greater than $10^{-5}$. The shorter table in the paper uses margins greater than $1/2000$. These integers specify phases of the limiting model. They do not specify a lower bound on $T$ for validity of the asymptotic expansion.

The second script checks the 251-step comparison order, all first returns, the lag bounds and strict orbit witnesses. Three small independent returns provide an explicit volume error bound. The script verifies each numerical entry of the first-return frequency table. The analytic construction of the common cut and the orbit and frequency arguments are in the supplement.

The Lean library has five entry imports and depends only on mathlib. Run from the repository root after installing the pinned toolchain and dependencies.

~~~sh
lake build TableFrequencies
lake env lean -j1 -t0 -DwarningAsError=true papers/table-frequencies/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/table-frequencies/Audit.lean
lake env leanchecker -v TableFrequencies.MomentBias TableFrequencies.Turning \
  TableFrequencies.Orthants TableFrequencies.Seven TableFrequencies.Bridge \
  TableFrequencies.Ordered TableFrequencies.Spacing TableFrequencies.SignControl \
  TableFrequencies.Frequency TableFrequencies.Strips TableFrequencies.Coding \
  TableFrequencies.StepCharges TableFrequencies.DropBoxes TableFrequencies.DropCertificate \
  TableFrequencies.FourSteps TableFrequencies.StepBridge TableFrequencies
~~~

| Modules | Formal conclusion |
| --- | --- |
| `Turning`, `MomentBias` | Supporting-plane identity, sign of the quadratic remainder, moment formulas, positivity and strict increase of the cubic correction. |
| `Orthants`, `Seven` | Soundness of the three-coordinate cuts. The kernel checks all five anchor budgets and verifies the screening lists against all 729 shifts. |
| `Bridge`, `Ordered`, `Spacing`, `SignControl` | Charge tests through twenty suffice. The modular check covers all $17^3$ possible shift differences. `Grid.seven_from_band` deduces the charge bound three and at most seven winners from the row error bands, direction of coincident tests, initial bound four and minimality. |
| `Frequency`, `Strips`, `Coding` | Uniformly negligible changes preserve all finite-word frequencies. `coded_frequencies` transfers model frequencies under the one-sided charge bounds and the fixed-strip hypotheses. Positive uniform frequency implies bounded gaps. |
| `StepCharges`, `DropBoxes`, `DropCertificate` | Five comparisons are equivalent to five integer boxes and to all 729 local tests for a decrease. The kernel checks the upper corners. |
| `FourSteps`, `StepBridge` | The lag-four criterion is a single box. Given consistent charge comparisons through 22 and the stated initial budgets, `Steps.local_certifies_decrease` transfers the five tests to both local minima and `Steps.tie_forces_midpoint` proves the minimum cost at lag two is three. |

The analytic estimates giving the row and charge bounds, the application to sufficiently large integer totals, the interval enclosures, projected offset sets, strict orbit witnesses, Haar equidistribution, word growth and limiting real distribution are outside these Lean statements. The [independent statements](Statement.lean) expose the inputs of the finite and transfer theorems. The [audit](Audit.lean) traverses imported proof terms for each declaration and accepts only the three standard foundational axioms.
