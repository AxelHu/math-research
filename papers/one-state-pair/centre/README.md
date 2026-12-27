# The mean length of a moving window

[Paper 346, §7](../paper.pdf#page=18) · [Lean](Centre.lean) · [Verification](#verification)

Consider the two length-$L$ windows in the paper. There is a central block of $n$ letters, possibly empty. The word read at offset $(i,j)$ has length $m=n+L-i+j$ for $0\le i,j<L$. Set $K=n+L$. Can one charge $K$ letters per observation without tracking the length of each word?

Write $q_m=\Pr(S_0=s,S_m=t)$, $\pi_s=\Pr(S_0=s)$ and $\rho=\pi_s\pi_t$. The mass of visits and the mass of letters are

$$
 W=\sum_{i,j}q_m,\qquad Z=\sum_{i,j}m q_m .
$$

**Mean length.** Fix an active pair. If $K\to\infty$ and eventually $W>0$, then [the mean length divided by $K$ tends to one](Centre.lean#L303),

$$
 \frac{Z}{KW}\longrightarrow 1 .
$$

This holds with no restriction on how the widths vary. If $L\to\infty$, the two [stronger limits](Centre.lean#L246) $W/L^2\to\rho$ and $Z/(KL^2)\to\rho$ hold uniformly in $n$. This argument uses the ergodic theorem for the two endpoint indicators. It needs no mixing rate or description of admissible residue classes.

## A finite estimate

For a state $s$ write

$$
 e_s(L)=\frac12\,\mathbb E\left|
 \frac1L\sum_{i=0}^{L-1}\mathbf1_{\{S_i=s\}}-\pi_s
 \right|,\qquad e=\min(e_s(L),e_t(L)).
$$

For **every** $n\ge0$ and $L\ge1$ the [visits](Centre.lean#L226) and [letters](Centre.lean#L235) satisfy

$$
 \left|\frac W{L^2}-\rho\right|\le e,\qquad
 \left|\frac Z{KL^2}-\rho\right|\le e .
$$

To see the factor $1/2$, let $G$ be a centred integrable random variable. Then
$\mathbb E[\mathbf1_B G]=\mathbb E[(\mathbf1_B-1/2)G]$, whose absolute value is at most $\mathbb E|G|/2$. Now put $Q_r=L^{-1}\sum_{h<L}q_{r+h}$. Applying the estimate with $B=\{S_0=s\}$ to the centred frequency of $t$ starting at time $r$ gives [the terminal bound](Centre.lean#L135) $|Q_r-\rho|\le e_t(L)$. Instead fix the terminal observation at time $r+L-1$ and use the frequency of $s$ starting at time zero. For initial time $i$, stationarity gives the summand $q_{r+L-1-i}$. Summing in reverse order gives [the initial bound](Centre.lean#L169) $|Q_r-\rho|\le e_s(L)$. Both estimates are independent of $r$.

Reflect the first offset. Now $m=n+1+i+j$. The two indices play the same role, so in the sum for $Z$ we may replace $i+j$ by $2i$. Consequently

$$
 \frac W{L^2}=\frac1L\sum_{i<L}Q_{n+1+i},\qquad
 \frac Z{K L^2}=\frac1{KL}\sum_{i<L}(n+1+2i)Q_{n+1+i}.
$$

This [identity](Centre.lean#L42) holds for any sequence $q$. The coefficients on each side [sum to one](Centre.lean#L33) and are nonnegative. This proves both bounds. The factor $1/2$ is [attained](../examples/WorkedValues.lean#L225) for $L=1$ in the alternating source with opposite endpoints and $n=0$.

By the [ergodic theorem](Centre.lean#L121), $e\to0$. In wide windows the mean-length result follows by dividing the two limits. For all remaining widths below any fixed threshold, use $|Z/(KW)-1|\le L/K$ when $W>0$, since every observation is [within $L$ of $K$](Centre.lean#L277).

## Consequence for estimating entropy

In the setting of the paper, take $N(V)=\sum_{i,j}q_mB_m(V)$ in bits, with zero contribution from an inadmissible offset. The [first normalization](Centre.lean#L342) $N(V)/(KW)$ tends to $R(V)$ whenever $K\to\infty$ and the windows are eventually nonempty. In wide windows the [second normalization](Centre.lean#L357) $N(V)/(K L^2\rho)$ also works. For either positive denominator $z$ and a nonempty window,

$$
 \left|\frac{N(V)}z-\frac{N(V)}Z\right|
 \le \log_2|\Lambda|\,\left|\frac Zz-1\right|.
$$

This [perturbation bound](Centre.lean#L371) follows since an $m$-letter word carries at most $m\log_2|\Lambda|$ bits. It holds simultaneously for every compatible family. Thus even the two infima in §2 change by a vanishing amount after multiplication by the fixed entropy coefficient. A strict uniform margin persists.

## What can fail

Both failures occur for [one source and one fixed pair](../examples/ClockExample.lean#L351). Cycle through three phases with stationary initial phase, use independent fair bits, and take $f_{i,b}(x)=2i+b+(2/5)x$. Conditional on a phase the two tails of the symbol process are independent, and the common state is that phase. For the same initial and terminal phase, $q_m=1/3$ at multiples of three and zero elsewhere. Within a phase the translations distinguish the bit strings since the tail cannot cancel the first unequal bit. Thus $B_m(0)=m$ on every admissible row.

* At $n=0,L=2$ the four lengths are $1,2,2,3$. Only the last contributes. Hence $Z=1$ and $KW=2/3$. The true zero-space cost $1/\log_2(5/2)$ is below one. With $KW$ the cost becomes $3/(2\log_2(5/2))>1$, reversing the decision.
* At $L=1$ and $K$ a positive multiple of three, $W=1/3$ and $\rho=1/9$. Using $K L^2\rho$ triples the entropy term however large $K$ becomes.

The exact denominator $Z$ avoids both errors.

## Verification

Build `OneStatePair` with the locked dependencies, then run from the project root

~~~sh
bash papers/one-state-pair/centre/verify.sh
~~~

The script compiles this one supplement with Lean 4.29.0, prints the axioms of 15 statements and replays the added module against the compiled library. The main paper has its own [full audit and fresh replay](../verify.sh). A [separate Lean proof](../margins/Stability.lean#L101) passes the estimate to both infima and to the unique minimizer. Its [verification script](../margins/verify.sh) also checks the survival theorem and its endpoint example. The [worked examples](../examples/README.md) derive both reversals from the original law, including [identification of the common state](../examples/ClockSource.lean#L182) and the [row entropy](../examples/ClockExample.lean#L76). Run the [examples script](../examples/verify.sh) to check them.

Axel Hu sponsored the work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
