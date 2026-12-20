<!-- 232 probability -->
# Entropy tangents and rare orbit segments near Haar measure

AxelHu, with Codex · Preprint 232 · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/EntropyTangents.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a probability invariant under multiplication by two multiplicatively
independent integers, write `D_r = log r − H_r`, using the partition into
`r` equal half-open arcs. If `D_r` tends to infinity while `D_r / log r`
tends to zero, the paper classifies the possible first-order limits on a
weighted space of Fourier series. Each limit is a positive singular
invariant measure of mass at most one, minus its mass times Haar measure.
Every such limit occurs.

At equality for the first Fourier coefficient, the rare orbit segments
away from Haar concentrate at a common fixed point. Theorem 2 specifies
the multiplier for these segments even when the original integers share
prime factors. Theorem 4 gives an additive constant at coefficient one
for phases in any closed set missing the common fixed points. The argument here leaves the uniform
bounded remainder at extremal phases open. See [Preprint 236](../bounded-remainder/paper.pdf) for that bound.

Theorems 1, 2 and 4 and the first bound in Corollary 3 are independent of
Preprint 224. Only (7), which combines the estimates at the two ends,
also uses [Fast returns force rational atoms for circle multipliers](../return-entropy/paper.pdf).
The positive entropy input in this paper is the nonergodic
Rudolph–Johnson theorem as stated by Bourgain, Lindenstrauss, Michel and
Venkatesh in [Theorem 1.3](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf#page=2).

## Verification in Lean

[Statement.lean](Statement.lean) fixes the types of three main interfaces.
The [library entry](../../formal/EntropyTangents.lean) imports these
[proof modules](../../formal/EntropyTangents).

| Part | Checked steps |
| --- | --- |
| `Frequencies`, `Characters`, `Window` | The missing-prime condition implies nonzero residues, row separation and a bound on class sizes. Complex orthogonality and a residue Parseval identity give the exact second moment. |
| `Fiber`, `Drift`, `Costs` | Hellinger and weighted KL estimates, the conditional digit bound, the finite chain identity, the convex prefix estimate and normalization of the remainder. |
| `Martingale`, `Suffix`, `Finite` | Starting with a finite law disintegrated by tail and digit, derive centered orthogonality, variance and drift, then bound the whole weighted sum of squared spectra in `Window.finite_word`. |
| `Visits`, `Labels` | Sliding-window counts, persistence of distinct labels modulo the coprime part, cardinality of the label list and its soft entropy cost. |
| `Rigidity` | For a measure on the real parameter `0 < u ≤ 1`, the first moment and truncated price inequality imply a unit point mass at one. Finiteness is initially required only away from zero. |

The finite word theorem takes the root phases, the conditional laws,
the dependence of later innovations on earlier suffixes and a bound
on total conditional deficit as inputs. The endpoint theorem starts
from the truncated price inequality. The passage from the circle to
those inputs, the empirical limit and entropy arguments, the use of
Rudolph–Johnson and the identification and realization of the tangents
remain paper proofs. The files do not contain a Lean proof of the
entire article.

Run from the repository root with its pinned Lean environment.

```sh
lake build EntropyTangents
lake env lean -t0 -j1 -DwarningAsError=true papers/entropy-tangents/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/entropy-tangents/Audit.lean
```

[Audit.lean](Audit.lean) checks every declaration in the 13 modules
including the library entry. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Use the following command sequence to replay the modules in the
kernel checker after the build.

```sh
set -- EntropyTangents
for file in formal/EntropyTangents/*.lean
do
  set -- "$@" "EntropyTangents.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
```

## Finite examples

Run the [independent checks](../../tools/check_entropy_tangents.py)
with Python 3.10 or newer and the standard library.

```sh
python3 -B -O tools/check_entropy_tangents.py
```

The script counts label collisions and sliding windows with integers,
tests the second moments on nonuniform finite word laws including
zero-probability suffixes, and checks two explicit mixtures. Floating
point evaluations of entropy and complex sums are diagnostics. No
numerical result enters the proof.
