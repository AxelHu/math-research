<!-- 252 geometry -->
# Real multipliers and changes of word order in holomorphic iterated function systems

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/RealMultipliers.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

See [Chapter 3](https://hexagonmath.org/pdf/2612.06322v1#page=66) of the [unified monograph](../../monographs/exact-overlaps/README.md) for the classification by periodic multipliers.

Let a finite family of univalent holomorphic maps send a bounded plane domain compactly into itself, with no common fixed point. The multiplier of a word is the derivative of the product at its fixed point.

**Real multipliers.** Every multiplier is real exactly when the maps preserve a nonempty relatively closed regular real-analytic curve, possibly disconnected, or a common univalent coordinate makes them homotheties. Theorem 1 answers the question after Corollary 1.7 of [Feng and Rapaport](https://arxiv.org/pdf/2608.17137v1#page=7). In the curve case without such a homothetic coordinate, one can straighten a suitable curve to a finite union of intervals in the linearizing coordinate of any chosen word.

**Order and local statistics.** In a system without a simultaneous affine coordinate, a bounded number of adjacent exchanges can approximate prescribed ratios exponentially well while preserving short block counts. The allowed targets lie in compact subsets of the positive reals if the multipliers are real, and of the punctured plane otherwise. The construction allows specified letter counts and arbitrary common words at both ends.

**How long a window is needed?** Write α for the slowest exponential contraction rate. The least window forcing small multiplier discrepancy in words of length n lies between (log n − log log n)/α and (log n)/α up to bounded errors. Both endpoints occur at every α > 0. Section 10 sharpens the estimate when only a few positions may change. It also gives binary examples realizing the discrepancies in all longer block counts simultaneously. With ordinary counts through length k, at length 2k the words can first differ. Fractional linear systems still give identical multipliers there. An explicit quadratic example separates them.

## Verification

The [Lean statement file](Statement.lean) starts from the domain and map assumptions. It gives fixed point existence and uniqueness, Theorem 1 including the finite-interval assertion, and a guide to the other verified results.

- The library proves the uniform bounds on the maps, the common exterior comparison, finite exchanges preserving counts, the critical exponent, and forcing and necessary length estimates. It includes the weighted bounds when a letter attains the derivative cap.
- `RealMultipliers.Example.exact_endpoints` and `RealMultipliers.Example.Slow.exact_endpoints` verify the two real three-letter examples, including minimal windows and transposition costs for actual periodic multipliers. The fast example uses arrays of bits. The slower one uses a single exchange in each repeated piece.
- The prescribed-target construction, the nonreal extensions of the sharp examples, the prediction argument, the sharp binary bounds, the length-2k boundary and the full frequency estimates have paper proofs. The Lean statements identify the portions of the finite construction and the rectangle estimates available for those arguments.

Two separate finite checks are provided. The [multiplier check](../../tools/check_real_multipliers.py) uses Python 3.10 or later and mpmath for high-precision comparisons. The [binary check](../../tools/check_unmatched_blocks.py) uses just the Python standard library. It exhausts the small Hamming-distance-two cases, checks the simultaneous missing-block construction and compares actual fixed-point multipliers with the first-order expansion. Run with Python assertions enabled.

~~~sh
lake build RealMultipliers
lake env lean -j1 -t0 -DwarningAsError=true papers/real-multipliers/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/real-multipliers/Audit.lean
lake env leanchecker -v RealMultipliers
lake env leanchecker --fresh -v RealMultipliers
python3 tools/check_real_multipliers.py
python3 tools/check_unmatched_blocks.py
~~~
