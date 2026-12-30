<!-- 394 algebra -->
# Cyclic vectors and the Hilb-vs-Quot comparison for plane branches

[PDF, 27 pages](paper.pdf) · [TeX](paper.tex) · [Sections](cyclic/) · [Lean](../../standalone/curve-flags/formal/CommutingLifts/CyclicLifting.lean)

A single moving vector records the boundary condition for ideals under
a change of coordinates at one Newton slope. The transfer for weight
polynomials uses the monodromy character argument and the
[torus comparison](../torus/). The paper gives a separate rule for
localized classes.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats simultaneous invertibility over an infinite field,
color-preserving conjugacy, rotation estimates and a triangular
lifting argument for systems of equations. Algebraic charts, monodromy,
the geometric transfer, Hall identities and the final comparison are
paper proofs.

[Build and replay](../../standalone/curve-flags/) · 4 modules in the lists below · 16 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [cyclic](../../standalone/curve-flags/checks/cyclic-axioms.lean) | [List](../../standalone/curve-flags/evidence/cyclic-modules.list) | `Cyclic.simultaneous_unit`, `Cyclic.pure_conjugacy`, `Cyclic.Rotation.wellFounded`, `Cyclic.triangular_bijective`, `Cyclic.projected_surjective` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/curve-flags/), run

~~~sh
python3 examples/cyclic_checks.py
~~~

Uses the Hall action in power sums, interpolation in the length
variable and independent enumerations in a power basis and a
normalization basis. The dependencies on the torus scripts are
included in the project.
