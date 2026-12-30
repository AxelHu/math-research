# Formal coverage

This is a map from the research questions to selected statements. The authoritative assumptions are the Lean types, including the definitions of the predicates that occur in them. [Statement.lean](../Statement.lean) prints 48 types and the axiom reports of six examples. [PhaseNorms.lean](../formal/PhaseNorms.lean) is the library entry point. Most of the names below are relative to `PhasePrices`.

## What to inspect

| Argument | Entry points and limits |
| --- | --- |
| Prices and asymptotic cost | `Realizable.dual`, `Realizable.catalyst`, `Cost.duality` and [NormWires](../formal/NormWires/README.md). The abstract price theorems have model hypotheses. In particular the catalyst formula in `Realizable` takes the cycle construction as a hypothesis. The concrete analytic and geometric realizations must be checked separately. |
| Geometric readings and finite supports | `Grid.abelian_grid_rank`, `Reading.arbitrary_recover`, `Hull.simultaneous_domination`, `Split.two_bases_max_gl`, `Triangle.block_factorization`, `Pattern.universal` and `Access.critical_charge`. These include algebraic and finite parts of the geometry. They do not verify every analytic limit or price law in Parts I–IV. |
| Observation before adding records | [PriceImaginary](../formal/PriceImaginary) covers matching, low moments and witnesses. See `Imaginary.first_observation`, `Imaginary.raw_all_powers`, `Imaginary.Roots.first_k` and `Imaginary.Affine.first_k`. The affine theorem assumes a nonsquare, the specified cardinality and order, and excludes cardinality five. [Five.first_three](../formal/PriceImaginary/First.lean) is a separate five-element calculation. |
| Joint differences and the order of a phase | `Polar.relative_degree`, `Spectrum.exact_bound`, `Polar.witt_relative_degree`, `Polar.nonlocal_iff_infinite`, `Polar.joint_finite_iff_primary`, `Attain.staircase_with_infinity`, `Depth.height_gain`, `Depth.depth_floor`, `Depth.spike_profile`, `Depth.ceiling_profile`, `Spike.degree_spike`, `Spike.spike_many` and `Low.phase_degree`. Check the field, dimension, number of slots and local subgroup in each statement. |
| Simultaneous realizability | `Attain.simultaneous` and [Primary.simultaneous](../formal/PricePrimary/Both.lean) include a construction over a field of the specified size. Given a finite stage bound, one frame realizes the admissible profiles in the stated range, including the order constraint in `Primary`. This is an existence assertion for a frame. It does not classify all profiles on an arbitrary previously chosen list of readouts. |
| Positive powers | `Parity.field_power` and `Parity.field_cycle` use spanning over a finite field and the additive space of state classes in [PriceParity](../formal/PriceParity). Read equality in that space through its affine equivalence relation. The connection to actual local operators also uses the original-state comparison. |
| Word records and local operators | `Rectangle.raw_record_iff_bilateral`, `RecordUnitary.projective_iff_bilateral`, `RecordSingle.comparison_iff_erasure`, `RecordSingle.comparison_iff_double`, `RecordSingle.comparison_repeat` and `RecordSingle.comparison_protected` treat different formulations and multiplicities. See [Conclusion.lean](../formal/PriceRecordSingle/Conclusion.lean) for `one`, `two_bilateral` and `many_original`. These are normalized matrix comparisons. [OriginalLU](../formal/PriceRecordArity/Original.lean) has two gates per original letter. The erasure assumption is substantive for single readers. |

The normalized readout hypothesis in [Support.lean](../formal/PriceRectangle/Support.lean) requires coordinate rows, a coefficient one in each row, connectivity along common ones, at least two coordinates and generation of the field. The reduction to such a presentation matters. The theorem `RecordSingle.lu_of_power` has a direction and assumes equality of positive multiples in the class space. By itself it does not prove the classification for arbitrary returned auxiliary states.

## Boundary of this audit

The price and extraction estimates in the general tensor model, the full quantitative and optimal-catalyst arguments, the continuous-list theorems of Part VII, the recorded first orders and separation in Part VIII, and the full fixed-readout analysis of Part IX rely on proofs in the manuscript. Some use the formalized ingredients above. The two companion texts are paper proofs. The [finite examples](../examples/README.md) are a separate source of reproducible calculations.

The 73 ordered source modules in [ordered.sha256](ordered.sha256) are included unchanged from the [comparison library](../comparison/), under the MIT license. They count toward the 807 core modules. Counts refer to declarations in these namespaces, including auxiliary and generated declarations. They are not counts of mathematical theorems in the manuscript.

## Reproduce the checks

Use the pinned Lean 4.37.1 toolchain at the project root. For an independent build, extract a fresh source archive and populate only its pinned dependencies before building. For the core check we reused the dependency cache and built all local modules.

```bash
set -euo pipefail
sha256sum -c --quiet notes/ordered.sha256
lake build PhaseNorms SquareRepair RankTransport Splitting ChainComparison
lake env lean -j1 -t0 -DwarningAsError=true Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true Audit.lean
lake env lean -j1 -t0 -DwarningAsError=true ExtensionAudit.lean

# Name every project library explicitly and compare the actual module list.
mapfile -t libs < <(awk '/^\[\[lean_lib\]\]/{getline; gsub(/"/,"",$3); print $3}' lakefile.toml)
test "${#libs[@]}" -gt 0
mkdir -p .local
lake env leanchecker -v "${libs[@]}" >.local/replay.log 2>&1
diff -u <(find formal -name '*.lean' | cut -c8- | sed 's/\.lean$//;s,/,.,g' | LC_ALL=C sort) \
        <(sed -n 's/^replaying //p' .local/replay.log | LC_ALL=C sort)
lake env leanchecker -v --fresh PhaseNorms
```

[Audit.lean](../Audit.lean) imports all 807 core modules with private declarations and checks the declared inventory. The core audit reported 807 modules, 11,378 declarations and 7,722 proof constants. The only collected axioms were `propext`, `Classical.choice` and `Quot.sound`. A compiler-generated constructor-tag implementation for `Weyr.Probe.Channel` is identified explicitly, checked against its safe definition and excluded from logical dependencies. Generated recursion implementations likewise require safe parents and are barred as dependencies of the checked nonpartial declarations.

[ExtensionAudit.lean](../ExtensionAudit.lean) checks the additional 102 modules, with 1,618 declarations and 1,089 proof constants. The core module list matched the core source tree. The separate fresh replay of the root with its imports also succeeded. These checks test formal correctness within the given definitions. Evaluating the correspondence between those definitions and the intended mathematics requires reading both the statements and the paper.
