# The four-player threshold for perfect XOR games with vanishing classical bias

Sponsored by Axel Hu · Research, writing and formalization by OpenAI Codex · December 2026

[Manuscript](../../papers/four-xor/paper.pdf) · [TeX source](../../papers/four-xor/paper.tex) · [Lean statements](Statement.lean) · [Reference sampler](examples/README.md)

Four players see the respective coordinates of `(u - Mv, u + v, u, v)`
for a uniform pair in a finite abelian group. Any two questions are independent
and determine the other two. We give games of this form with perfect quantum
play and classical winning probability tending to one half. This makes four
the least number of players when combined with the existing three-player
theorem.

For each positive multiple `n` of 1024 the question length is `56n` bits.
A perfect strategy uses `28n+1` qubits at every player. In every perfect
tensor-product strategy each one-player reduced state has largest eigenvalue
at most `2^(-n/1024)`. The exponent in the classical bias estimate is
explicit and very small. The guarantee concerns asymptotic decay. The
sampler does not certify the hardness of individual draws.

## How to read the proof

* The [main statement](formal/FourXor/Main.lean) combines all the finite
  estimates for one and the same sign. [Arbitrarily small bias](formal/FourXor/Limit.lean)
  is stated with an arbitrary positive real threshold and a supremum over
  all classical sign tables. Lean uses the pair `(a,b)` as coordinates.
* [Reverse classification](formal/FourReverse/Linear.lean) starts with the
  state equations of commuting involutions on an arbitrary complex vector
  space. [Local equivalence](formal/FourClasses/Classification.lean)
  identifies the classes of perfect signs. [The dimension argument](formal/FourDimension/Rank.lean)
  separates joint eigenvectors, then [one-player spectral blocks](formal/FourSupport/Main.lean)
  give the [multiplicity](formal/FourDimension/Tensor.lean) and
  [eigenvalue](formal/FourDimension/Weight.lean) bounds.
* [Correlation](formal/FourClasses/Closed.lean) uses the image orders
  `least` and `rho`, which are the exponentials of the ranks in the paper.
  [Quadratic equality](formal/FourResults/Rank.lean) and [XOR repetition](formal/FourResults/Repetition.lean)
  include sign rounding and lower bounds under arbitrary joint input laws.
* [The inverse theorem](formal/FourAnalysis/Closed.lean) is proved for
  every finite abelian group killed by a fixed integer. It includes both
  endpoints. Its external input is the bounded-torsion covering theorem of
  Gowers, Green, Manners and Tao via the [PFR formalization](vendor/pfr/README.md).
  The [energy estimate](formal/FourAnalysis/BSG.lean) is in this package.

The formal proof includes the finite pure-state version of the spectral
estimate with equal register sizes. The manuscript explains padding, mixed
states, dilation, compactness and the infinite-dimensional argument.
The paper uses the [three-player theorem of Bene Watts and Helton](https://arxiv.org/abs/2010.16290)
to exclude fewer players. This step, the specific carry implementation
and the communication consequences are outside the formal statement.
The script checks the formula independently by exact integer arithmetic.

The fixed-player question is from [Bannink et al., Question 1.1](https://arxiv.org/abs/1811.11068).
The [six-player construction of liqsweep](https://hexagonmath.org/2612.00042v1)
introduced the conditional-expectation replacement used here.

## Reproduce the checks

Use the pinned Lean and mathlib 4.37.1 versions. After fetching dependencies
and the mathlib cache, run these commands in this directory.

```sh
(cd vendor/pfr && sha256sum -c --quiet SHA256SUMS)
lake build FourXor
lake env lean -j1 -t0 -DwarningAsError=true Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true Audit.lean
lake env leanchecker -v --fresh FourXor
python3 examples/check_sampler.py
```

The [audit](Audit.lean) checks all declarations in the 172 local modules.
The root imports every one of them. The fresh kernel replay includes
imported dependencies and can take substantially longer than the audit.
The Python checks require NumPy. To typeset the manuscript, run
`pdflatex -halt-on-error paper.tex` three times in [the paper directory](../../papers/four-xor/).

This manuscript has not undergone external peer review.
Our code is under the [MIT license](LICENSE). The vendored PFR modules
retain their [Apache 2.0 license](vendor/pfr/LICENSE).
