<!-- 264 probability -->
# One carry record for a whole fibre of circle multiplication

AxelHu, with Codex · Preprint 264 · [Paper](paper.pdf) · [TeX](paper.tex)

Let P, a ≥ 2, Q = aP + 1, and A = 1 for a = 2 or log a otherwise.
A denominator d ≥ 2 is admissible when d is coprime to P and, in
the case a = 2, also to P + 1. It may share primes with Q.

## Main results

**Theorem 1.** A single set of O(1 + (log d)/A) integer carries
distinguishes all lifts over every fibre of multiplication by d.
For N the largest sum of the two indices of a recorded carry, one has
N = O(1 + (log d)/A). The separation tolerates perturbations of size
at most Q⁻ᴺ. In particular, knowing the record and the M-cell of dX
determines the dM-cell of X whenever dM ≥ Qᴺ.

**Corollary 2.** Let X have any Borel probability law on the circle,
invariant under P and Q. Write E for the mean squared distance from
zero, and use natural logs. Put f(v) = v(1 − log v) for 0 < v ≤ 1,
f(0) = 0, and f(v) = 1 + log v above 1. Then

```text
max{ H(X | dX), H_{dM}(X) − H_M(dX) } ≤ C (1 + (log d)/A) f(a² E)
```

with an absolute constant C and the precision threshold above. There
is no additive term. The bound is uniform as P varies. For one fixed
multiplier there is a shorter base-expansion proof with constants
depending on that multiplier.

**Theorem 5.** At a = 2 put h = P + 1 and let b be the largest divisor
of d coprime to h, allowing arbitrary d. For an invariant law on the
layer of reduced denominator d with E < 1/64,

```text
H(hX) ≪ f(E) log(2b)
log |⟨P,Q⟩ mod d| ≪ 1 + f(E) log(2b).
```

For arbitrary mixtures of layers dividing d, the first bound has
an additional term O(E log(2d)). The examples in Section 6 show that
the small-energy logarithm and the extra term for mixtures are both
needed. A four-point example rules out a sufficient resolution threshold
depending only on d. The optimal dependence on the multipliers remains open.

The last subsection describes the obstruction for a hypothetical
nonatomic zero-entropy measure invariant under two and three. An upper
bound on conditional entropy alone need not force a lower bound on
information left undetermined by a tail.

## Verification

[FibreEntropy](../../formal/FibreEntropy.lean) imports 24 proof modules.
It depends on [TwoStrips](../two-strips/paper.pdf), first published at
[526eb8d](https://github.com/AxelHu/math-research/tree/526eb8daf05d4f42cd1e0d01b8042d5bd4231bff/papers/two-strips).
[Statement.lean](Statement.lean) checks the main signatures and
[Audit.lean](Audit.lean) checks the declarations of all 25 new modules,
including the entry module.

| Argument | Formalization |
| --- | --- |
| Weighted ordering, repeated factors, zero evaluations, exact summation | `Residual`, `Selection`, `Budget` |
| Union of lattice rectangles with simultaneous rounding | `Footprint`, `Area`, `Dimensions`, `Record` |
| Short relation over the integers and labelled prime factors | `Polynomials` |
| Bounded heat solutions, transfer, arithmetic of projections, all factors | `StripHeat`, `AxisBarrier`, `Clearing`, `SingleFactor`, `Reading` |
| Theorem 1 including half-open grid cells | `Separation` and `Grid` prove `separating_record`, `Separates.exact` and `Separates.finite` |
| Gibbs bound on arbitrary probability spaces and the geometric code | `Information`, `Decoder`, `Alphabet`, `Profile` |
| Invariance, carry integrals and exact conditional entropy | `Energy`, `CodeBound`, `Conditional` |
| Corollary 2 with C = 10¹² | `Main` proves `fibre_entropy` and `fibre_entropy_finite` |
| Last averaging step of Lemma 6 | `Mask` proves `mask_budget` and `choose_mask` for finite incidence data |

All theorem names are in namespace `FibreEntropy`. The formal record
uses common padding at the long ends of the rectangles. For
T² = max(1, log(2d)/A), its size is ≤ 10¹¹ T² and every i+j+1 is
≤ 4 · 10⁷ T². The formal bound using `precision` takes the ceiling of
the latter as N. The local entropy statement `Separates.entropy`
allows the actual maximum i+j.

The input is any probability measure on the real line, projected to the
circle by taking fractional parts. Invariance is equality of the two
pushforwards. Grid entropies are Shannon entropies of the explicit floor
labels. The extra unused label in `cell` makes the definition total.
The exact conditional entropy is defined by the infimum over finite
measurable observations of the tail. The identification of this definition
with disintegrated entropy is standard and is used only in the paper.

The arithmetic construction of the prime masks, the group and mixed-layer
bounds of Theorem 5, the examples, the fixed-multiplier estimate and the
asymptotic consequences are paper arguments. The Lean code for masks
proves the weighted averaging implication with the incidence hypotheses
as inputs.

## Reproduction

Use the pinned toolchain from the repository root.

```sh
lake build FibreEntropy
lake env lean -t0 -j1 -DwarningAsError=true papers/fibre-entropy/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/fibre-entropy/Audit.lean
set -- FibreEntropy
for file in formal/FibreEntropy/*.lean
do
  set -- "$@" "FibreEntropy.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
python3 -B -O tools/check_fibre_entropy.py
```

The audit permits only `propext`, `Classical.choice` and `Quot.sound`.
It checks that proof declarations do not use the compiler's recursive
evaluation helpers for the total functions `increments` and `footprint`.

The [Python script](../../tools/check_fibre_entropy.py) uses only
integer and rational arithmetic and the standard library. It checks
18,777 labelled plans, 59,700 finite observations on 271 admissible
triples, 12,493 prime masks, 63 sharp orbits and 306 four-point examples.
For the finite samples it tests a seven-by-seven initial square contained
in the proof's strips with a resolution matched to the smaller square.
These samples are independent checks, separate from the uniform proof.
