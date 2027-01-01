# Reading a critical self-affine law at one threshold

## What is in the archive

The three verifiers check selected formal results. The recovery proof reaches the uniform single-threshold conclusion from the matrix hypotheses. The rare-step and coincidence proofs cover specific estimates. See [recovery](proof/README.md), [rare steps](modes/README.md) and [coincidences](contact/README.md) for the exact scope. The full Hausdorff dimension statement, the general coincidence measure, cancellation test and quadratic asymptotics still rely on the paper.

The 143 earlier modules are in `strictphase/formal`. Their original [verification receipt](strictphase/audit/verify-1.log) is an input even for a fresh build. Keep these files byte-for-byte, including line endings. No private checkout or previous object directory is needed.

## Verifying with Linux, Git, Python 3 and Lean 4.29.0

Unpack the archive in an empty directory. Start in that directory, with the Lean toolchain on PATH, or use elan with the included lean-toolchain file. Use the supplied Lake manifest to obtain the nine pinned packages. Do not run `lake update` to substitute newer revisions.

```sh
lake exe cache get
lean --version
python3 -B -u proof/verify.py "$PWD" "$PWD/strictphase"
python3 -B -u modes/verify.py "$PWD"
python3 -B -u contact/verify.py "$PWD"
```

The initial dependency fetch may need a network connection. If the mathlib cache is unavailable, use `lake build Mathlib`. To reuse an already built Lake project at the same revisions, replace the first argument after each script name with its absolute path and skip the dependency fetch. Leave the second argument of the recovery verifier unchanged. Each verifier checks the checked-out revisions and tracked files before using the dependency objects.

The recovery command as printed compiles and replays 154 modules. To reuse verified objects for the preceding 143 modules, append their object root as one more argument. The verifier checks them against the supplied receipt. The [recovery](audit/recovery-1.log), [rare-step](audit/modes-1.log) and [coincidence](audit/contact-1.log) logs document the earlier incremental check of recovery and isolated checks of the other packages. Together they cover 23 new modules and 220 proof constants, including generated declarations.

To check the archive contents before fetching dependencies, run `sha256sum -c SHA256SUMS` from the unpacked directory.
