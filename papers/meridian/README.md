<!-- 397 algebra -->
# Adjoining a smooth branch and the homology of torus links with an axis

[PDF, 17 pages](paper.pdf) · [TeX](paper.tex) · [Sections](meridian/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/BranchTransfer.lean)

Adjoining a smooth branch gives two specializations of the same
incidence formula, one for ideals and one for normalization lattices.
For torus links with one extra axis the marked braid recursion
matches a pair of intervals in a lattice value set. The ORS
application uses the [parabolic torus comparison](../torus/).

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the weighted incidence identities over finite fields,
including a free parameter and both specializations, and verifies
the two-window product with its terminal condition. The motivic
transfer, purity criterion, categorified braid moves and the link
theorems are paper proofs.

[Build and replay](../../standalone/curve-flags/) · 5 modules in the lists below · 17 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [meridian](../../standalone/curve-flags/checks/meridian-axioms.lean) | [List](../../standalone/curve-flags/evidence/meridian-modules.list) | `Branch.free_parameter`, `Branch.transfer`, `Branch.Windows.two_windows`, `Branch.Windows.marked_path` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/meridian.py
python3 examples/meridian.py 3,2,3,14 2,3,5,9 3,4,3,9 5,3,2,11 4,6,5,7 6,4,3,10 6,9,5,6 7,4,3,8
~~~

The first argument d is the total linking number. The rational
function tests use integer polynomials after clearing denominators.
Additional finite-field tests count nested ideals, including
equations with higher terms.
