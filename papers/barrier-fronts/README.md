<!-- 315 probability -->
# Two fronts at a periodic critical barrier for branching random walk

AxelHu, with Codex · Preprint 315 · [Paper](paper.pdf) · [Source](paper.tex) · [Formal statements](Statement.lean) · [Audit](Audit.lean) · [Finite tests](checks/verify.py)

A branching random walk is killed above a nonnegative barrier. Each particle independently produces a finite family of displacements with the same law, allowing dependence between siblings. The offspring number $N$ has finite mean. The weighted law

$$
 E_Q f(X,D)=\mathbb E\sum_{i=1}^N e^{-\xi_i} f(\xi_i,N)
$$

is a probability with $E_Q X=0$ and $0<\sigma^2=E_Q X^2<\infty$. For positive survival probability and for the profile results we assume $E_Q(\log D)^{2+\eta}<\infty$ for some $\eta>0$.

## Periodic corrections

Set $h_*=(3\pi^2\sigma^2)^{1/3}$ and $A=3h_*/2$. For $x=\log n$ let $z_0=x$, $z_i=\log z_{i-1}$ and $d_i=dz_i/dx$. From a sufficiently late generation the barrier has the form

$$
 G(n)=A n^{1/3}\left(1-L(x)-\sum_{i=1}^R d_i(x)^2 B_i(z_i)\right).
$$

The $C^1$ periodic functions $B_i$ can have unrelated periods. Starting at $\kappa_1=1$, take the lowest periodic eigenvalue $\lambda_i$ of $-4\partial_z^2+1-\kappa_i B_i$. At a zero eigenvalue the positive eigenfunction $\phi_i$ gives the next coupling

$$
 \kappa_{i+1}=\kappa_i\langle\phi_i^2\rangle\langle\phi_i^{-2}\rangle .
$$

Append a zero function to ensure a first nonzero eigenvalue, at level $j$. For the weighted tail $T(W)=E_Q[X^2\mathbf 1_{\{|X|>W\}}]$ the hypothesis at this level is

$$
 T(e^{x/3})/(3\sigma^2)=L(x)+o(d_j(x)^2),\qquad
 L(x)=O(x^{-1-\delta}),\qquad L'(x)=O(x^{-2-\delta})
$$

for some $\delta>0$ and eventually $C^1$ function $L$. Theorem 1.1 gives extinction for $\lambda_j<0$ and positive survival probability for $\lambda_j>0$ under the family moment above. For example, the first ground state $2+\cos z$ moves the next constant threshold from $1$ to $1/\sqrt3$. The single periodic inverse-square criterion has an antecedent in [Schmidt, Theorem 1](https://doi.org/10.1090/S0002-9939-99-05069-8).

If $T(W)=\lambda/(\log W)^2+O((\log W)^{-2-\delta})$, the threshold for $A n^{1/3}(1-b/(\log n)^2)$ is $b_c=1+3\lambda/\sigma^2$. There is positive survival probability at equality under the stated family moment. Matching only the first-order equivalent of the tail can leave equality undecided.

## The two positions

Theorem 1.2 gives two centers $m_+<m_-$ separated on the scale $E_n=n^{1/3}d_j(\log n)$. For a particle started at a late time $n$ at any $y\le G(n)$, the negative logarithm of its survival probability is $(y-m_-(n))_++o(E_n)$. On an event of positive probability the population follows the positive branch $m_+$.

Vary $B_j$ by an additive constant $c$ while $\lambda_j(c)>0$. A switch at $c$ means that some vertex alive under $G_c$ has an infinite line satisfying $G_r$ at every strictly later generation for some $r>c$ in the same parameter range.

**Theorem 1.4** gives a single event of probability one on which the profile is determined simultaneously for every such $c$ and every finite initial segment. On survival choose $m=m_+$ when a switch is possible and $m=m_-$ otherwise, using the centers at $c$. The minimum $M_n$ and the number $Z_n(u)$ of particles at or below $u$ satisfy

$$
 M_n=m(n)+o(E_n),\qquad
 \log(1+Z_n(u))=(u-m(n))_++o(E_n)
$$

uniformly over $u\le G_c(n)$. The switch can be delayed. Section 7 gives an atomic example in which using the harder parameter from the beginning of the formula would miss a surviving line that can switch later.

The two countable sets in Theorem 1.3 concern only failure of the positive branch. For each fixed parameter outside a deterministic countable set the positive branch holds almost surely on survival. On almost every tree, at most countably many parameters on that tree can give survival without a switch. Whether this second branch actually occurs on survival remains open under the stated hypotheses.

The paper uses the marked path martingale, the sine tilt and the terminal interval estimate from [Preprint 311, Survival at the critical absorption barrier for branching random walk](../critical-absorption/paper.pdf), Lemmas 2.1, 3.1 and 3.2. The moving intervals use its Section 4. The [companion overview](../critical-absorption/README.md) describes the assumptions and formal coverage of that paper.

## Formal coverage

The [BarrierFronts library](../../formal/BarrierFronts.lean) contains 16 modules and an import root. Its only external imports are from Mathlib.

| Modules | Verified statement |
| --- | --- |
| Sine, Test, Correlation | A linear combination of the neighboring padded sine values controls both shift correlations on a real interval. The test is any measurable function with values in $[0,1]$ vanishing outside the interval. |
| Truncation, Symmetrize, Uniform, Product, Tail | A truncated independent pair, Fubini's identity for the killed walk, iteration, the translation of a starting point, and the probability bound on the actual finite product sample space. |
| Ground, Averaging, Remainder | Differentiation of the slope and weight of a nonzero solution, the exact logarithmic change of variable, the two changes of periodic coefficients, and explicit cubic error bounds for both directions. |
| Mixing, Envelope, Transition | A Lipschitz interpolation tending to one, its speed almost everywhere and a quantitative Riccati inequality under the stated gap and speed bounds. |
| Conditional, Exceptions | Finite products, convergence of the conditional probabilities on an exhausting filtration, and countability of parameters with positive failure probability given separated positions and the stated conditional product bounds. |

For width $W>0$ and cutoff $U\ge0$ write $m_i=E[X^i\mathbf1_{|X|\le U}]$. For any measurable real displacement on a probability space, independent steps and every starting point,

$$
 P(\text{stay in }[0,W]\text{ up to }n)^2
 \le (W+1)\left(1-\left(\frac{\pi}{W+1+8U}\right)^2(m_0m_2-m_1^2)\right)^n.
$$

For a centered law with finite second moment and $U>0$ the formal result also gives an exponential estimate with $m_0m_2-m_1^2$ replaced by $\sigma^2-T(U)-2(\sigma^2/U)^2$. This proof uses a padded sine with a continuous width parameter. The finite-chain argument on paper gives the same leading coefficient. The interpolation in Lean allows any function $0\le\gamma\le1-\epsilon$ tending to zero, including oscillating errors, and uses a supremum over the entire real line.

The last example in [Statement.lean](Statement.lean) assumes the finite lists of trials and one-particle bounds in `PositionedTrials`. The theorem `countable_from_positions` in [Exceptions.lean](../../formal/BarrierFronts/Exceptions.lean) then proves a deterministic countability statement. Section 6 verifies the hypotheses in the branching model. In its notation, take the two centers $m_{-,1}(k),m_{-,2}(k)$ and error allowance $d E_k/4$, where $d E_k$ is the lower bound on their separation. The passage to a common event for arbitrary finite initial segments and the countable set depending on the tree are proved on paper.

The existence of periodic solutions, reduction through arbitrarily many levels, the marked lower bound, moving intervals, first crossings, the branching estimates and examples are also paper arguments. **Theorem 1.4 and its proof in Section 7 are entirely on paper.** In particular the formal results do not construct the continuum of coupled barriers or prove the selection of the two profiles.

## Verification

After registering the library, run `lake build BarrierFronts`, check `Statement.lean` and `Audit.lean` with `lake env lean -j1 -DwarningAsError=true` and replay with `lake env leanchecker -v BarrierFronts`. The audit checks all declarations in the library and reports the allowed compiler-generated recursion helpers.

Run `python3 papers/barrier-fronts/checks/verify.py` with Python 3.10 or newer. It uses the standard library to check finite walk probabilities, both changes of variables and conditional finite products by rational arithmetic. The periodic example uses numerical quadrature. The tests concern finite examples of the listed estimates. To build the paper run pdfLaTeX three times on `paper.tex` in this directory.
