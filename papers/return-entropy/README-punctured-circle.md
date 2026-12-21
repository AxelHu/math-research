# Inverse-fiber entropy on the punctured circle

Addendum to [preprint #224](README.md) · [PDF](punctured-circle.pdf) · [TeX](punctured-circle.tex) · [Finite checks](../../tools/check_punctured_circle.py)

A positive Radon measure on the circle minus zero may have infinite mass near zero. Assume invariance on this punctured space under two multiplicatively independent integer multipliers. For each multiplier, integrate the Shannon entropy of its conditional inverse-branch probabilities over the nonzero base points. Dividing by the logarithm of that multiplier recovers exactly the largest multiple of Haar probability dominated by the measure.

Theorem 2 of the main paper supplies a probability estimate in Section 2. Sections 3 and 4 use a Poisson sum, conditioning on one jump in the full preimage of a compact set, followed by a small-intensity limit. Mass mapped to zero is allowed. The remainder after subtraction of the Haar component has deterministic inverse fibers almost everywhere.

The script checks branch permutations after translation, the corresponding conditional weights including a translated zero fiber, and the base-digit conventions using rational arithmetic. The limits and the probability estimate are proved on paper.

## Reproduction

From the repository root, use Python 3.10 or later and a standard TeX installation.

~~~sh
python3 -B -O tools/check_punctured_circle.py
cd papers/return-entropy
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error punctured-circle.tex; done
~~~

The addendum has a written proof and a finite check. The Lean coverage described in the [main paper's guide](README.md) applies to the main paper.
