# Shared-label elimination

Use `import NormWires`. Participant indices have type `I` with `[Fintype I]` and `[DecidableEq I]`. For example take `I := Fin m`. Labels and probes use `Finset I` throughout. Label hypotheses are imposed only when `2 ≤ S.card`. The carrier `M` is any commutative monoid. The predicate `Admissible d f` has fields `mul` for additivity on products and `lip` for the absolute gap bound. The latter implies nonnegativity of d.

## Entry points

* `eliminate γ hm hf hh he hw hb` takes the unit-label hypotheses and returns a witness with denominator `3^m - 2*m`, evaluated in ℝ. The hypotheses are the cardinality bound, admissibility of f and of all probes, equality of all probes on X and Y, unit-label responses, and the bound on absolute unit-label slopes. The response is zero if the probe support contains the label support, one otherwise.
* `eliminate_unit γ hm le_rfl hf hh he hw hb` uses the best uniform denominator `budget m = 3^m - 2 * 2^m + 1`. In particular the budgets for two, three and four participants are 2, 12 and 50 respectively.
* `eliminate_family γ w a hm hf hh ha hγ hw` uses the same uniform budget on an arbitrary parameter type D. A label `γ S k` has f-value `w k * a S`. Probe responses are either zero or `w k`. The weights and all slopes can be signed. For log-scaled labels use the same base for both measurements.
* `eliminate_scaled a hf hh hC` is the general theorem. It requires `charge a ≤ C`. The conclusion applies simultaneously to all labels of every weight with these slopes and all input pairs invisible to the probes. Choosing `hC := le_rfl` gives the data-dependent charge and needs no uniform slope bound.

For the general form the explicit map is `fun u => corrected f h a u / C`. It depends only on f, the probes, the slopes and C. The two distinguished monoid elements play no role in the definition.

## Bounds and scope

For each support S the empty probe and one singleton probe have identical unit-label responses and opposite Möbius coefficients. The full probe always vanishes on labels. Deleting these terms leaves `2^|S| - 2` terms on proper supports and one fewer on the full support. Each term costs at most one before multiplication by the absolute slope. Summation plus the original witness gives the stated budget.

`Sharp.attainable_iff hm hC` proves sharpness for every m ≥ 2 and every positive denominator C. The underlying model has one real coordinate for the witness and one for each probe with the maximum distance. A signed product of labels with slopes alternating by support size comes within distance one of a pure displacement of size `budget m` along the witness coordinate. Thus every admissible witness annihilating all labels has absolute gap at most one there. The abstract example does not assert optimality for a particular tensor model, where further restrictions may hold.

## Local check

Run `lake build NormWires` at the repository root. For an additional check of named declarations against the standard axiom set, run `bash formal/NormWires/check.sh` in the same Lean 4.37.1 environment. The script uses the project's Lake search path, prepends its temporary output directory, and writes its logs under `formal/NormWires/.local/`. The repository-wide audit is described in [the formal coverage notes](../../notes/formal-scope.md).
