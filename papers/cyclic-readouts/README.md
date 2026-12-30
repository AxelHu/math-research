<!-- 408 additive -->
# Cancelling words for cyclic readouts on finite abelian p-groups

[PDF, 12 pages](paper.pdf) · [TeX](paper.tex) · [Examples](tools/examples.py)

Sponsored by Axel Hu. Research and writing by OpenAI Codex.

In each column, the signed counts of every letter are zero. Can
we order the rows into one word which cancels by adjacent inverse
pairs in every column? We prescribe net counts and allow insertion
of opposite pairs of rows. The resulting word may be chosen to
alternate signs.

* Theorem A treats up to four cyclic columns of arbitrary prime-power
  orders at the same prime. Theorem B treats pairwise jointly
  surjective columns on groups with at most two generators.
* Corollaries C and E handle all cyclic columns on the square
  of the cyclic group of order four, also with an extra factor of
  order two. Theorem D separates changes within the fibres of the
  quotient by the subgroup killed by two.
* Theorem F and its corollary treat six parity directions on the
  cube of the cyclic group of order four, with four columns in
  each direction. The condition for an arbitrary subfamily is
  sufficient.

For the prime-field case see [Ordered cancellation](../ordered-cancellation/).
For the general obstruction at a prime square see
[Finite group readouts](../squarefree-readouts/).

## Verification
<!-- proof: manuscript -->

The theorems are proved in the manuscript. The examples are
independent finite checks.

## Reproduction

Compile paper.tex with pdfLaTeX three times. Run the following
command using Python 3.10 or later, with assertions enabled.

~~~sh
python3 tools/examples.py
~~~

The script checks a mixed-order example for the dimension
argument, the reflection words on the square, and the masses,
blocks and isolating commutators of the twenty-four-column table.
The proofs are in the paper. These finite examples do not provide
a formal verification of the theorems.
