<!-- 302 probability -->
# Gaussian limits and sharp Fourier cutoffs for semigroup sums

Preprint #302 by AxelHu, with Codex. Read the [paper](paper.pdf) or its
[LaTeX source](paper.tex).

For a fixed finite set of generating primes the mixed Gaussian moment
test is the escape probability of a signed sum of independent draws
from the squared coefficient weights. The simultaneous test at order
`q` uses the strict tail above `B/q`. The weak and functional tests
require every positive fraction of the cutoff. These statements apply
uniformly over the finite-band class in Section 1, with its upper
frequency restriction. Section 6 classifies the possible path laws in
a thin band.

Section 7 uses the particular exterior and derivative-window laws from
[Preprint #292](../derivative-decay/paper.pdf). The uniform frequency
exponent there can be taken strictly larger than the mean logarithmic
contraction. The converse for arbitrary sampling laws does not impose
a restriction on those particular conditional laws.

## Verification

The [library entry](../../formal/SemigroupLimits.lean) imports
[the modules](../../formal/SemigroupLimits). The [checked statements](Statement.lean)
include the following results.

* `SemigroupLimits.Ratios.fourth_bound` proves the fourth-moment case
  of Proposition 2.2 from a finite dictionary of minimal ratios. It
  includes reduction of words, the choice of an arrow for every
  position, the sum over incidences, the collision bound and finite
  Fourier inversion. The external arithmetic input is `Ratios (4*n) S R`.
  For the paper take `S` to be the signed semigroup with zero adjoined,
  and use Lemma 2.1 for a finite set `R` containing zero.
* `SemigroupLimits.dual_estimate` proves Proposition 4.1 with a free
  complex target. The cutoff in Lean is a nonnegative integer, so take
  the floor of a finite real cutoff. For the escaping spectrum `W`
  the upper squared bias is at most `energy W / 4` and the lower one
  is at least `energy W / (1024 * fourthConstant n R)`. The witness
  has an analytic periodic lift, real values in `[1/2, 3/2]`, integral
  one and an exact two-sided Fourier gap. Both the exponential series
  in the Banach algebra and the choice of phase and sign are checked.
* `RowLaw` proves finite product sampling, the symmetric increment
  estimate, the two strict-tail inequalities used in Corollary 1.2,
  and the comparison of the pairing expression in (4.2) with the
  crossing probability given an additive error bound.

The [audit](Audit.lean) checks declarations in every imported module of
this library. It disallows unsafe and partial declarations and permits
only `propext`, `Classical.choice` and `Quot.sound`. The proof of
arithmetic finiteness, the tested Wick approximation including the
derivation of (4.2), the asymptotic and probabilistic limit theorems
and the conformal dynamics remain mathematical proofs in the paper.

From the repository root after its Lean dependencies have been set up,
run the following commands.

```sh
lake build SemigroupLimits
lake env lean -j1 -t0 -DwarningAsError=true papers/semigroup-limits/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/semigroup-limits/Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v SemigroupLimits
```

To rebuild the PDF run `pdflatex -no-shell-escape paper.tex` three
times in this directory.
