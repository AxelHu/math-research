<!-- 236 probability -->
# A bounded remainder for entropy and Fourier coefficients of circle multipliers

AxelHu, with Codex · Preprint 236 · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/BoundedRemainder.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let the probability measure μ on the circle be invariant under two
multiplicatively independent integers P and Q, each at least two.
Partition the circle into r equal half-open arcs starting at zero,
write H_r for the entropy in nats and put D_r = log r − H_r. For
integers 1 ≤ k ≤ r, the paper proves

```text
D_r(μ) ≥ |μ̂(k)| log(r/k) − C(P,Q).
```

The additive constant is uniform in the measure, scale, frequency and
phase. The argument does not give an effective value. Haar measure
mixed with equally weighted atoms on the k-division points shows
sharpness when k is coprime to PQ. The constant must be at least log 2.

The proof uses the near-Haar estimates of
[Entropy tangents and rare orbit segments near Haar measure](../entropy-tangents/paper.pdf).
For the near-atomic end it gives a marked-point estimate and local
argument in Sections 2 and 5. See also
[Fast returns force rational atoms for circle multipliers](../return-entropy/paper.pdf).
The positive entropy input is Rudolph–Johnson in the form stated by
Bourgain, Lindenstrauss, Michel and Venkatesh in
[Theorem 1.3](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf#page=2).

## Verification in Lean

[Statement.lean](Statement.lean) fixes the types of four central
interfaces. The [library](../../formal/BoundedRemainder.lean) loads
[the proof modules](../../formal/BoundedRemainder) and depends on
[EntropyTangents.Labels](../../formal/EntropyTangents/Labels.lean).

| Paper | Modules | Verified steps |
| --- | --- | --- |
| Section 1 | `Grid` | Two-cell overlap, branch coding and reduction to the first mode at the ceiling of r/k with loss at most 2 log 2. |
| Section 2 | `Markers` | Divisibility for the three-neighbour rule, denominator bounds from the active exponents, and the bound on a geometric run. |
| Sections 3 and 7 | `Entropy`, `Coding`, `Information`, `Transport` | Mass-weighted chain and coding inequalities, information under projection or a binary event, equality of joint entropies under a carry permutation, and the entropy cost of a mismatch. |
| Section 7 | `Digits`, `Reverse`, `Hellinger`, `Profiles` | Integer carry and suffix identities, the reverse chain rule, the KL and square-root estimates, and control of conditional entropy under refinement. |
| Section 7 | `Moments`, `Restriction`, `Sublaw` | Squared errors summed over all digit positions for an ambient law or a dominated sublaw. |
| Section 8 | `Local`, `Stability`, `Anchors` | Local information costs, stability of a full word under a shift and the final linear estimates on the two selected parts. |

Here are the constants in the word estimates. Use a positive weighted
finite sample of mass one. The old and new words R and R′ have the same
law, take values below p^m and satisfy R′ ≡ aR + Z modulo p^m. Let p₀
divide p and be coprime to a. The conditional entropy profile at each
digit is the entropy in nats of its residue modulo p₀ given the full
suffix. The new suffix need not determine the old one.

* `transport_moment` bounds the sum of mean squared changes in the m
  profiles by 16 p₀ I(R;Z).
* `restricted_transport` bounds the analogous sum for two profiles
  computed separately from the restrictions of the two laws to an
  event E. The bound is 48 p₀ I(R;Z) + 24 p₀ log 2. The expectation
  includes the weight of E.
* `word_transport` evaluates the **same** restricted profile at R and
  R′. It adds 3 m (log p₀)² δ, where δ bounds the change of the
  restricted word law against tests in [0,1]. Splitting the sample
  weights allows arbitrary dominated sublaws. The zero-mass suffixes
  use entropy zero. For the normalized profiles in the paper, divide
  these estimates by (log p₀)² when p₀ > 1.
* `stability` assumes a = q^j and p₀ > 1 coprime to q. Set
  K = m log p, L = m log p₀ and c = max(0, 1 + log Pr(R)/K) on
  each sampled word, with c′ defined analogously. The bound is
  L E|c−c′| ≤ 2 ((L+2K) E min(c,1−c) + I(R;Z) + log 2 + 1).

These are finite theorems. Extracting the joint laws and estimating
their parameters from circle measures, the full marked-point count,
the record-scale choice, compactness and positive entropy arguments,
the two endpoint estimates and the final asymptotic contradiction
remain paper proofs. In particular the library does not formalize the
entire circle theorem.

## Reproduction

Run these commands from the repository root with its pinned toolchain.

```sh
lake build BoundedRemainder
lake env lean -t0 -j1 -DwarningAsError=true papers/bounded-remainder/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/bounded-remainder/Audit.lean
```

[Audit.lean](Audit.lean) traverses all declarations in the 17 modules
including the library entry. Its axiom list permits only `propext`,
`Classical.choice` and `Quot.sound`. After building, replay the
modules with the kernel checker.

```sh
set -- BoundedRemainder
for file in formal/BoundedRemainder/*.lean
do
  set -- "$@" "BoundedRemainder.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
```

Run the [finite diagnostics](../../tools/check_bounded_remainder.py)
with Python 3.10 or later. The script uses only the standard library.

```sh
python3 -B -O tools/check_bounded_remainder.py
```

It checks integer and rational arithmetic for multiplier adjustment,
marked-point propagation, tilted rays and grid boundaries. It exercises
the entropy identities on nonuniform samples including shared factors,
noninvertible suffix maps, nonstationary sublaws, crossings of the
local-information threshold and the sharp mixtures. Floating-point
entropy values serve only as diagnostics. No numerical estimate enters
the proofs.
