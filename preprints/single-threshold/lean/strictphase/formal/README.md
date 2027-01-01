# LatticeRead

[The matrix theorem](LatticeRead/Application.lean#L28) constructs a single family of critical profiles in the full-rank lattice case. On one event of full measure in translation space it gives a uniform real-height cap expansion, a weak limit of strict level measures at every fixed phase and a geometric word-length bound on the correction. See [the assumptions](LatticeRead/Clock.lean#L22), [the scalar conclusion](LatticeRead/Derivatives.lean#L142), [the strict level tests](LatticeRead/Contraction.lean#L216), [the finite measures](LatticeRead/Weak.lean#L113), [the cap tests](LatticeRead/Grid.lean#L112) and [the determinant expectation](LatticeRead/Expectation.lean#L185).

## Reproduction

From this directory with Lean 4.29.0 on the path, run

```sh
python3 -B verify.py /path/to/entropy-and-tensors
```

Use the reference checkout with commit `718c7450b1c71325da75f55ed386fa8d35541c4d`, the nine pinned dependencies and their usual compiled files. The default builds all 143 local modules in a new temporary directory and replays them. Extra arguments may name compiled object roots for the 124 inherited modules. Reuse requires both source and object SHA-256 pins. The 19 LatticeRead modules are always compiled and replayed. [Routes](Routes.lean) checks the declarations of all local modules for unsafe declarations, local axioms and extra axiomatic dependencies, and prints the principal statements.
