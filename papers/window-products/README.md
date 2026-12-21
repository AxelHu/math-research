<!-- 222 geometry -->
# Finite resolution and sparse covering exceptions for self-similar sets on the line

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/WindowProducts.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Preprint 222, AxelHu with Codex. Take finitely many similarities $f_a(x)=b_a+\lambda_a x$ with $0<|\lambda_a|<1$, allowing overlaps and orientation reversals. Write $f_w(x)=B_w+\Lambda_w x$ for a word, $K$ for the attractor, $D$ for its box dimension and $q$ for its quasi-Assouad dimension.

* If $D<1$, then $q>D$ holds exactly when at infinitely many lengths $m$ one can find $2^{\gamma m}$ or more words with a common signed multiplier $\lambda$, translations in an interval of length $|\lambda|$ and translation distances at least $2^{-Am}$. Both $\gamma>0$ and $A<\infty$ are fixed.
* If $q<1$, fix $\epsilon,\delta>0$. Record $j$ if for some $2^j\le t<2^{j+1}$, $L\ge\delta t$ and $x\in K$, covering $K\cap\overline B(x,2^{-t})$ takes more than $2^{(D+\epsilon)L}$ balls of radius $2^{-t-L}$. The recorded indices split into finitely many sequences with successive gaps tending to infinity, allowing finite pieces. The local exponents converge to $D$ in uniform moving averages over $j$.

The second assertion permits infinitely many exceptions. Whether $q=D$ always holds on the line remains open in [Fraser's Question 17.5.3](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=3).

## Two companions

[Delayed separation in finite families of similarities](late-bands.pdf) · [TeX](late-bands.tex)

One band of substantial separation can give a strict dimension increase even when its delay divided by the word length is unbounded. Sections 2–4 treat different short laws, a common-scale entropy estimate, and one interval of fine resolutions for proportional subwords under $D<q<1$. Section 5 gives a weighted finite-entropy identity.

[Stationary projections at fixed and predictable resolutions](stationary-windows.pdf) · [TeX](stationary-windows.tex)

For an ergodic stationary coding the information per fine digit converges in $L^1$ to the projected dimension uniformly over deterministic coarse levels and grid origins. The supremum is outside the expectation. Sections 5–6 give two examples where a choice made from past durations changes the conclusion. The examples use the original measure in the sampled cell. Section 3 uses the sparse-scale lemma in [preprint 116](https://github.com/AxelHu/entropy-and-tensors/blob/bd7792c05b4d30eaf28ee346e3b0ba78a4f6af00/papers/dependent-clock/paper.pdf). Section 4 constructs a three-map system after specifying a countable family of sublinear widths.

The main paper is independent of both companions.

## Verification

The Lean module checks the invariance and exact difference of a selected coordinate exchange, signed affine insertion, scheduling and summation of a finite local information test, the deduction of sparse indices from separated gains, and the resulting uniform moving-average bound. Its statements take finite arrays, a local test, or gain hypotheses as specified in [Statement.lean](Statement.lean). The coupling estimate in total variation, conditional information identities, geometric realization, and dimension conclusions are proved on paper. The stationary results are also paper proofs.

From the repository root with the pinned Lean toolchain, run

```sh
lake build WindowProducts
lake env lean -t0 -j1 -DwarningAsError=true papers/window-products/Statement.lean
lake env lean -t0 -j1 -DwarningAsError=true papers/window-products/Audit.lean
lake env leanchecker -v WindowProducts
```

For the PDFs run `pdflatex` three times on each TeX file in this directory.
