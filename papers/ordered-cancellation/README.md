<!-- 406 additive -->
# Ordered cancellation and phase correlations on linear codes over prime fields

[PDF, 19 pages](paper.pdf) · [TeX](paper.tex) · [Lean](../../standalone/tensor-prices/comparison/OrderedChecks.lean)

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

Two lists of codewords have the same symbol counts in each column.
After adding the same multiset to both lists there is a common
alternating order in which every column cancels freely.
A six-row example needs two additional rows. A different relation
of length four already detects every nonlocal phase in a specified
one-parameter family on that code.

For independent inputs we bound the joint phase correlation by a
fixed positive power of the product of individual optima. We give
sharp exponential constants for two blocks of readouts, and allow
different challenges to have identical question tuples. For sum
games we characterize perfect commuting play. This last application
concerns a single game.

## Verification

Use the [comparison package](../../standalone/tensor-prices/comparison/), pinned to
Lean 4.37.1. Run the following from that package directory.

~~~sh
lake exe cache get
lake build OrderedTranslation OrderedGluing OrderedFibers
lake env lean -j1 -t0 -DwarningAsError=true OrderedChecks.lean
lake env leanchecker -v OrderedPhases OrderedTranslation OrderedGluing OrderedFibers
~~~

* [Ordered lifting](../../standalone/tensor-prices/comparison/formal/OrderedTranslation/Consequences.lean)
  proves Theorem 1.1. The general argument also treats cyclic
  readouts at different primes.
* [The power bound](../../standalone/tensor-prices/comparison/OrderedChecks.lean) combines that theorem and
  [the bound from lifting](../../standalone/tensor-prices/comparison/formal/OrderedFibers/Alphabet.lean)
  in a single statement. This proves the uniform bound of Theorem 1.3,
  including its quantifiers over laws and phases. The explicit constants
  for particular gluing paths in the text are separate estimates.
* See [the sharp cyclic coefficient](../../standalone/tensor-prices/comparison/formal/OrderedGluing/CyclicOptimum.lean)
  and the [six-column case](../../standalone/tensor-prices/comparison/formal/OrderedGluing/Results.lean).
  The Fourier derivation in the text also gives the exact optimum
  under uniform sampling.
* Theorem 1.4 on sum games is proved in the paper. Its measurement,
  dilation and GHZ arguments are outside this formalization.

Run [the finite checks](tools/check_examples.py) with Python 3.10 or
later from the paper directory. They test all 720 orders in the
six-row example, 3,360 periodic binomial arrays, small group identities
and the game examples. To typeset the paper run these commands here.

~~~sh
python3 -B tools/check_examples.py
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex || exit 1; done
~~~
