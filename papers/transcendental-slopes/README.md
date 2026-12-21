<!-- 334 geometry -->
# Transcendental multipliers and ergodic approximation of exact map entropy

AxelHu, with Codex · Preprint 334 · [Paper](paper.pdf) · [TeX](paper.tex)

Consider invertible scalar affine maps over a field of characteristic zero with at least one multiplier transcendental over the rationals. A stationary law can always be approximated by ergodic laws while preserving both spelling entropy and exact map entropy in the limit, except in one class of systems. The exception requires noncommuting maps and a rank-one multiplier group modulo torsion with both signs among its exponents.

For real or complex scalar contractions the approximants can be chosen Markov of finite order, with positive transitions. On the graph the positivity requirement concerns allowed transitions. For similarities of the plane the transcendental multiplier must occur on a word preserving orientation. Section 7.3 gives a counterexample to a condition on an orientation-reversing letter alone.

## Lean proof of the two decoding statements in Section 7.3

[Source](../../formal/TranscendentalSlopes.lean) · [Statements and checks](Statement.lean) · [Theorem dependencies](Audit.lean)

The single module `TranscendentalSlopes` works with the actual similarities on the complex plane. A word is a list with the outermost letter first. A preserving digit records the two bits of $d$ and the label $c\in\{0,\ldots,p-1\}$. The symbol `none` denotes conjugation followed by division by two. We use $p=4k^2+1$, $\alpha=2k+i$ and $q=2\bar\alpha$. No primality condition on $p$ is needed.

* `pure_recovery` recovers a preserving word of a given length from the image of zero. The proof gives explicit coprimality identities, separates all $4p$ digits modulo $q$, and recovers a word of length $n$ from its cleared translation modulo $q^n$.
* `mixed_recovery` recovers a word with reversals from the image of zero, the positions of the reversals and the $c$ labels. The stronger congruence statement `mixed_residue` needs just the numerator $(2p)^n F_w(0)$ modulo $2^n$. It treats conjugation inside the recursion and uses coprimality in the Gaussian integers. The quotient modulo two need not be a field.

The statements hold for all natural $k$, including the paper's range $k\ge1$. These are the two finite injectivity results behind the entropy lower bounds. The smaller denominator in the upper bound, the Markov and entropy arguments, and the approximation and continuity theorems remain paper proofs.

[Joint exact map entropy and moving invariant projections](README-joint-projections.md) treats simultaneous approximation for several systems and an invariant subspace varying with the source.

## Verification

The [finite calculation](../../tools/check_transcendental_slopes.py) composes the actual similarities using rational arithmetic. It checks 77,382 words in two finite tests, one with a composite value of $p$. In the mixed case it compares the values within each class determined by the positions of the reversals and the labels. See the [reference output](digits_expected.txt).

From the repository root with the pinned toolchain, run

~~~sh
lake build TranscendentalSlopes
lake env lean -t0 -j1 -DwarningAsError=true papers/transcendental-slopes/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/transcendental-slopes/Audit.lean
lake env leanchecker -v TranscendentalSlopes
python3 -B tools/check_transcendental_slopes.py | cmp - papers/transcendental-slopes/digits_expected.txt
cd papers/transcendental-slopes
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
