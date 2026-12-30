<!-- 393 algebra -->
# Hilb versus Quot and the ORS formula for torus links

[PDF, 46 pages](paper.pdf) · [TeX](paper.tex) · [Sections](torus/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/PowerTransfer.lean)

The comparison covers the singularities wᵐ = zⁿ, including several
singular branches, with deformations preserving the leading terms
specified in the paper. We give the length shifts for flags and nesting
separately and deduce the ORS formula for positive torus links. The
[shared sections](parabolic/) also appear in the [parabolic paper](../parabolic/).
The source here compiles independently.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks five parts of the argument. They cover independence of
pivot rows after linear reduction, exclusion of a row under explicit
spectral sequence hypotheses, signs in residue transposition, power
sum compression and transfer through an action with correction terms.
The support theorem, cell geometry, descent, generation, identification
of the filtrations, Hilb-vs-Quot and ORS are paper proofs.

[Build and replay](../../standalone/curve-flags/) · 5 modules in the lists below · 13 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [torus](../../standalone/curve-flags/checks/torus-axioms.lean) | [List](../../standalone/curve-flags/evidence/torus-modules.list) | `Shift.PivotRows.independent`, `Shift.Bidual.no_last_row`, `Shift.Residue.transpose`, `Shift.PowerSums.compress`, `Shift.PowerSums.transfer` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/torus_series.py
python3 examples/torus_ideals.py
python3 examples/torus_ideals.py 4,6,3,13 4,6,5,8 4,10,3,11 6,4,5,8 6,9,5,8 5,7,3,9
~~~

The first script compares exact series. The second builds ideals
in truncated rings over finite fields. The four inputs are m, n, the
prime and the maximum length. The last line runs the longer examples.
These finite tests do not imply a comparison in complex cohomology.
