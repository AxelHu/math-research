# Planar real-analytic contractions with an attractor of lower dimension zero

[2612.09247v1](https://hexagonmath.org/2612.09247v1) · 10 pages · [PDF](v1/paper.pdf) · [TeX](v1/paper.tex)

## Lean proofs

The paper combines [111](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d/papers/staircase), [113](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d/papers/analytic-craters) and [115](https://github.com/AxelHu/entropy-and-tensors/tree/718c7450b1c71325da75f55ed386fa8d35541c4d/papers/sparse-markers).
The [main file](formal/IsolatedClusters.lean) treats the planar analytic example,
the finite-regularity example and the spatial rational example. See the
[scale criterion](formal/IsolatedClusters/Windows.lean), [cubic widths](formal/IsolatedClusters/CubicScale.lean)
and [explicit annuli](formal/IsolatedClusters/Plane.lean) for the new arguments.
The cited positive results are outside this check.

### Reproduce the proof checks

The added files import statements from three earlier papers. The
[verification script](formal/verify.py) reads the original libraries from a
fixed Git commit, checks the cached dependencies, builds the additions and
runs the [dependency](formal/Dependencies.lean) and [axiom](formal/Audit.lean)
checks. [Statement.lean](formal/Statement.lean) is the reader entry point.

On Linux with Lean 4.29.0, Git and Python 3.10 or later, start in this directory.
Use an existing checkout of the pinned revision if available.

```sh
git clone https://github.com/AxelHu/entropy-and-tensors.git upstream
git -C upstream checkout --detach 718c7450b1c71325da75f55ed386fa8d35541c4d
(cd upstream && lake exe cache get)
python3 formal/verify.py upstream
```

The full check includes a fresh kernel replay. For incremental work, run
`--phase base` once, then `--phase added` when the additions change.
Run `--phase replay` for the kernel check. Outputs stay in `.work/` and
`verification/`.

## Source and license

The PDF and TeX are unmodified copies from the linked Hexagon Math record.
Contributor: Axel Hu. AI assistance and human review are disclosed on the record.
No human authorship is claimed. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
