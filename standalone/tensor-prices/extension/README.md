# Ordered cancellation for finite group readouts

[Paper](../../../papers/squarefree-readouts/) · [Axiom queries](Audit.lean)
· [Comparison library](../comparison/)

This extension uses the sibling library with its checked-in Lake
manifest and Lean 4.37.1. From this directory, in a clean checkout,
run the following commands under Bash with Python 3.10 or newer.

~~~sh
cd ../comparison
lake exe cache get
lake build OrderedTransfer OrderedGluing Mathlib.GroupTheory.Transfer
cd ../extension
bash check.sh
~~~

The script compiles 45 modules in dependency order with warnings
as errors, checks 122 named axiom queries, and uses the independent
kernel checker on precisely the extension modules. Only the standard
axioms of propositional extensionality, choice and quotient soundness
are permitted. Scratch files are written to .build in this directory.

## Coverage

* [OrderedCriterion](formal/OrderedCriterion.lean) gives
  Squarefree.universal and Squarefree.cube. They include the digit
  test in the obstruction direction.
* [ScalarCriterion](formal/ScalarCriterion.lean) gives
  Squarefree.uniform_criterion and Squarefree.cube_criterion with
  the optimum over functions of whole columns. The implications
  use the positive squarefree theorem and the
  [arbitrary-law lower bound](formal/DigitPower.lean).
  The [average](formal/DigitAverage.lean) is a finite sum of roots
  of unity. Its expression as a ratio of sines is evaluated on paper.
* [Strategy modules](formal/OrderedStrategy/) cover the two carry
  targets, finite monomial operations and state sums, the signed
  witness, and the classical answer-group thresholds.

The product decomposition and integral projection formulas, the
Hilbert space interpretation of the quantum strategies, the general
commuting-operator criterion and the quantitative Schmidt bound
are proved in the paper. No finite example is used as an axiom.
