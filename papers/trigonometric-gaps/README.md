<!-- 325 analysis -->
# Zero-free arcs for prescribed trigonometric spectra

AxelHu, with Codex · Preprint 325 · [Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/TrigonometricGaps.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a nonempty finite set $A$ of positive real frequencies, $M(A)$ is the supremum of the lengths of intervals on which a real trigonometric polynomial with frequencies in $\pm A$ avoids zero. Equivalently, it is the shortest interval supporting a probability whose Fourier transform vanishes on $A$. We measure frequency in cycles per unit length. For integer frequencies Section 2 gives a finite real algebraic test for $\cos(\pi M(A))$.

## The four questions

The numbering follows [Kozma and Oravecz, page 2](https://arxiv.org/pdf/math/0601021#page=2).

1. **Arithmetic progressions, Section 3.** For $A=\{N+jb:0\le j\le K\}$, the known value is $(K+1)/(2N+Kb)$ for $b<2N$. For $K=0$ or $2N\mid b$ the answer is $1/(2N)$. In the remaining case $b>2N$, put $h=\lfloor b/(2N)\rfloor$. Then $M(A)=h/b+\arccos(x)/\pi$. The alternating phase equations and sign conditions in Section 3.3 specify a unique real algebraic $x$. The critical nonnegative polynomial is unique up to positive scaling at a fixed centre, and the shortest dual probability is unique there.
2. **Consecutive squares, Section 2.** For $A=\{(N+j)^2:0\le j\le K\}$ the order is $(1+\min(K,N))/N^2$, with absolute comparison constants. For $K=o(N)$ we have $M(A)=\frac{K+1}{2N^2}(1-K/N+O((K/N)^2))$. The best lower bound from pairing opposite terms of a prefix is attained exactly for $K=0$ or for $K=1$ and $N\ge2$. We leave the general limiting constant for $K$ comparable to or larger than $N$ undetermined.
3. **Independent random choices, Section 5.** Include each of $1,\ldots,N$ with probability $p$. Put $D_1=1/(2\min A)$ when the sample is nonempty and zero otherwise. The excess $M(A)-D_1$ has $L^q$ norm $O_q(p)$ for $1\le q<2$. When $p\to0$ and $Np\to\infty$ its squared $L^2$ norm has order $p^2\log(1/p)$. In this regime $M(A)/p$ is tight, the mean of $M(A)$ is $\tfrac p2\log(1/p)+O(p)$, and $\Pr(M(A)>px)\sim1/(2x)$ along $x\to\infty$ with $px\to0$. This includes $p=N^{-\delta}$ for every fixed $0<\delta<1$.
4. **Nets, Section 4.** For positive parameters and distinct subset sums let $A=\{a_0+\sum e_j a_j:e_j\in\{0,1\}\}$ and $L=2a_0+\sum a_j$. Then $M(A)\ge2^n/L$. Equality holds precisely when $\prod_{\lambda\in A}(z-e^{2\pi i\lambda/L})$ has nonnegative coefficients. Either $\sum a_j\le 2a_0$ or $\max_j(a_j-\sum_{1\le i<j}a_i)\le L/2^n$ for sorted steps suffices. The ratio to $2^n/L$ can be unbounded. Signed parameters can destroy symmetry. We give bounds and, for integer spectra, a finite test. We give no general closed formula in the strict or nonsymmetric cases.

## Opposite pairs and angular gaps

For $0<\lambda_1<\cdots<\lambda_m$ and $1\le r\le m$, put $L_r=\max_i(\lambda_i+\lambda_{r+1-i})$ over the first $r$ frequencies. Then $M(A)\ge r/L_r$. Equality requires all $r$ sums to be equal, the phase polynomial of that prefix to have nonnegative coefficients, and each remaining frequency to be congruent modulo $L_r$ to a prefix frequency. These conditions suffice. The normalized coefficients are the weights of the unique shortest dual probability at a fixed centre.

For $A=L-A\subset(0,L)$ we get $M(A)=m/L$ whenever all consecutive gaps in the sorted list are at most $L/m$. The gap across zero is unrestricted. Appendix A proves the coefficient inequality behind this test by a Pfaffian expansion and gives a more general sufficient condition.

## A separate extremal result

Among all choices of $m$ integers from $1,\ldots,N$, the minimum is $m/(2N-m+1)$. The unique minimizing set consists of the highest $m$ integers. Section 6 identifies its shortest dual probability on an explicit grid. For sufficiently small increases in the allowed length the frequency set is forced. The largest Wasserstein distance $W_1$ to the centred grid law has order the square root of the increase if $m\ge2$ and is linear to first order if $m=1$. Section 6 gives both leading constants.

## Finite checks

Section 7 explains the integer certificates in [`tools/check_progression.py`](../../tools/check_progression.py). Run the following command from the repository root with Python 3.9 or later. Only the standard library is needed.

```sh
python3 -B tools/check_progression.py
```

The last line should read `certified 28 integer brackets`. The verified interval of width $10^{-18}$ is for $\cos(\pi M(A))$. Taking the inverse cosine reverses the two endpoints. The floating-point angle and derivative columns are diagnostics. The general statements have proofs in the paper independent of these examples.

## Verification

[Statement.lean](Statement.lean) gives the main checked statements with their hypotheses. The library proves interval duality, the opposite-pair bound with the full equality criterion and grid law, the extremal theorem under a minimum spacing and an upper frequency bound, and the exact criterion for equality with the lowest half-period in a progression. For squares it proves finite bounds implying the two-term estimate and classifies equality with the best prefix bound. It also proves the missing-arc bound with its unique extremal probability, and the minimum for a prescribed cardinality. The appendix file [SkewDistance](../../formal/TrigonometricGaps/SkewDistance.lean) proves the nonsingularity step for strict negativity on the zero-sum subspace.

The finite real algebraic procedure, the nonresonant phase analysis for large steps, the nonuniform angular gap criterion including the Pfaffian identity, the random results and the sharp transport estimates are paper proofs.

From the repository root with the pinned Lean 4.29.0 toolchain, run

~~~sh
lake build TrigonometricGaps
lake env lean -t0 -DwarningAsError=true papers/trigonometric-gaps/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/trigonometric-gaps/Audit.lean
lake env leanchecker -v TrigonometricGaps
lake env leanchecker -v --fresh TrigonometricGaps
~~~

Run pdfLaTeX three times in the paper directory to resolve cross-references.
