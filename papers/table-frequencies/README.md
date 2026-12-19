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

## Verification

The [finite check](../../tools/check_table_frequencies.py) runs on standard Python 3.11+ with assertions enabled.

~~~sh
python3 -B tools/check_table_frequencies.py
~~~

The script brackets the three turning ratios by rational logarithm bounds. It then checks the threshold separation, the integer orthant cuts and the projected offset classification. The 89 interior orbit witnesses have rationally certified margins greater than $10^{-5}$. The shorter table in the paper uses margins greater than $1/2000$. These integers specify phases of the limiting model. They do not specify a lower bound on $T$ for validity of the asymptotic expansion.

The Lean library has four entry imports and depends only on mathlib. Run from the repository root after installing the pinned toolchain and dependencies.

~~~sh
lake build TableFrequencies
lake env lean -j1 -t0 -DwarningAsError=true papers/table-frequencies/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/table-frequencies/Audit.lean
lake env leanchecker -v TableFrequencies.MomentBias TableFrequencies.Turning \
  TableFrequencies.Orthants TableFrequencies.Seven TableFrequencies.Bridge \
  TableFrequencies.Ordered TableFrequencies.Spacing TableFrequencies.SignControl \
  TableFrequencies.Frequency TableFrequencies.Strips TableFrequencies.Coding TableFrequencies
~~~

| Modules | Formal conclusion |
| --- | --- |
| `Turning`, `MomentBias` | Supporting-plane identity, sign of the quadratic remainder, moment formulas, positivity and strict increase of the cubic correction. |
| `Orthants`, `Seven` | Soundness of the three-coordinate cuts. The kernel checks all five anchor budgets and verifies the screening lists against all 729 shifts. |
| `Bridge`, `Ordered`, `Spacing`, `SignControl` | Charge tests through twenty suffice. The modular check covers all $17^3$ possible shift differences. `Grid.seven_from_band` deduces the charge bound three and at most seven winners from the row error bands, direction of coincident tests, initial bound four and minimality. |
| `Frequency`, `Strips`, `Coding` | Uniformly negligible changes preserve all finite-word frequencies. `coded_frequencies` transfers model frequencies under the one-sided charge bounds and the fixed-strip hypotheses. Positive uniform frequency implies bounded gaps. |

The analytic estimates giving the row and charge bounds, the application to sufficiently large integer totals, the interval enclosures, projected offset sets, strict orbit witnesses, Haar equidistribution, word growth and limiting real distribution are outside these Lean statements. The [independent statements](Statement.lean) expose the inputs of the finite and transfer theorems. The [audit](Audit.lean) traverses imported proof terms for each declaration and accepts only the three standard foundational axioms.
