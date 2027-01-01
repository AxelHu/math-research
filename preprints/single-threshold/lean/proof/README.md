# Single-level recovery, Lean 4.29.0

This is a source delta for the separate strictphase package at the same toolchain and mathlib revision. The complete Lean archive includes the exact prior sources in strictphase/formal and the required receipt in strictphase/audit. No access to the research branch is needed. Its 143 modules supply the address construction, full-rank branch law, truncations and original qualitative conclusions. The exact SHA-256 of the required receipt is 6b8bf73af133beef74a0589b917482458a59a1f3e82e79c03dba4616312139bb.

## What is proved

- [RPMatrix.lean](RPMatrix.lean) proves `LatticeRead.RightPhase.uniform_recovery` for the same measurable density and the same full-measure translation event as the joint qualitative conclusions. Its hypotheses are the probability law on a finite alphabet, the full-rank linear parts with a common bound strictly below one half, the centered lattice and its maximal span, and additive Haar measures. `Arithmetic` includes strict positivity of the weights.
- [RPReading.lean](RPReading.lean) gives `OneLevel`. For every log height t at least h, the strict level set has positive volume, its volume times exp(t) is bounded below, and the difference between the uniform spatial average on that set and the coded expectation is at most K/t. K is independent of t and of every bounded measurable 1-Lipschitz test. The equality level is excluded.
- [RPPeak.lean](RPPeak.lean), [RPWeight.lean](RPWeight.lean) and [RPProfile.lean](RPProfile.lean) implement the real maximum proof. Propagate a near maximum from the walk average, cap the linear weight before inversion, and use one envelope simultaneously on the two height tails.
- [RPJumps.lean](RPJumps.lean) and [RPCost.lean](RPCost.lean) control all fixed signed displacements and then the forcing term. [RPSteps.lean](RPSteps.lean) iterates with a linearly growing initial bound. [RPSpace.lean](RPSpace.lean) applies it to two distinct truncations whose constant term cancels.
- [RPSecant.lean](RPSecant.lean) and [RPPacking.lean](RPPacking.lean) give a second output from `Data`, also exported by the matrix theorem. The cap loss divided by the threshold is nonincreasing. For any finite separated sample, `packing` bounds the sum of the low losses by one parent increment and one cap loss. `packing_count` counts large values. These statements include coincidences at endpoints.

The weighted summability and phase-wise little-o, the exponential bounds, exceptional-set dimension, interaction and barycentre criterion, integrated endpoint argument, random displacement and examples have paper proofs. The imported qualitative strictphase theorems do not carry an exponential rate in height.

## Verification

Use the pinned lean and leanchecker on PATH. The first argument is a Lake project with the nine pinned packages built. The second is the archived strictphase directory containing formal and audit. With no later arguments the verifier builds and replays all 154 modules. To reuse the previous verification, append one or more paths to its Lean object roots. The verifier checks each old source against the pinned receipt, checks any reused object, compiles the eleven new modules in an isolated temporary directory with warnings promoted to errors, checks declarations across all 154 modules and replays the new modules in the kernel. No source is read from a running Lake session.

```sh
python3 -B verify.py "$PINNED_PROJECT" "$STRICTPHASE" "$VERIFIED_OLD_OBJECTS"
```

See [verify.py](verify.py) and [Routes.lean](Routes.lean). Proof-constant counts include generated theorems. The allowed kernel dependencies are propext, Classical.choice and Quot.sound.
