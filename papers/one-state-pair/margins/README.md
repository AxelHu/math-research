# Surviving rows and stable scores

[Paper 346, Corollary 7.2](../paper.pdf#page=17) · [Window estimates](../centre/README.md) · [Lean audit](AuditMargins.lean)

How many rows still determine the candidate family after deletion? One row suffices for the corollary. In fact a positive fraction of the original letter mass lies in rows that each suffice on their own. One can also prescribe how much of each such row must survive. The natural endpoint for that prescription can fail.

## A positive fraction of the letters

Keep the hypotheses and notation of §7. Fix an active pair $s,t$, a base family $T$, an extension $V$ and the limiting minimum $D$. Write $f(V)$ for the limiting score, $\Lambda$ for the alphabet, and $\chi$ for the mean negative log contraction. With nonnegative word weights $w_j$, lengths $m_j$ positive on the support, and conditional losses $d_j$, set

$$
W=\sum_j w_j,\qquad Z=\sum_j w_jm_j,\qquad
\ell=Z/W,\qquad \lambda_j=w_jm_j/Z.
$$

Assume that eventually $Z>0$ and every positive-weight row is readable. Losses come from measurable events in the respective conditional laws. They may differ at repeated lengths. Suppose $\ell\to\infty$ and

$$
 0\le\delta<1,\qquad
 f(V)+\delta\,\frac{\ln|\Lambda|}{\chi}<D+1.
$$

**[Survival theorem](Retention.lean#L163).** For every $0\le\eta<1-\delta$ there is a $\gamma>0$ with the following property. Fix any minimum length $M$. In all sufficiently late samples, for every deletion of cost $\sum_j\lambda_j d_j\le\delta$, the indices satisfying all three tests below have total $\lambda$-mass greater than $\gamma$.

1. The index has positive weight and $m_j\ge M$.
2. More than an $\eta$ fraction of its conditional probability remains.
3. In this row alone, at most $h(V)-h(T)$ pairs of surviving words force $V$ over $T$, with the meaning of [forcing in the paper](../paper.pdf#page=5).

The constant $\gamma$ can be chosen before $M$. This measures the original letter mass of the qualifying indices. It gives no lower bound on their fraction by count. The forcing pairs may depend on the deletion.

**[Finite bound](Retention.lean#L133).** Choose $r>\delta$ with $r\le 1-\eta$ such that the strict score inequality still holds at $r$. The [single-row theorem](../../../formal/OneStatePair/PairLaw.lean#L247) gives an $N\ge\max(1,M)$ such that each readable row of length at least $N$ with $d_j<r$ supplies all the tests. Hence the qualifying letter mass is at least

$$
             1-\frac{\delta}{r}-\frac{N-1}{\ell}.
$$

Indeed, the rows with $d_j\ge r$ account for at most $\delta/r$ by Markov's inequality. The rows shorter than $N$ account for at most $(N-1)W/Z$. This [count](Retention.lean#L38) makes no independence assumption. We may take $\gamma=(1-\delta/r)/2$. The argument does not give an effective onset $N$ for every source.

For $T<V$, [the score hypothesis already implies](Retention.lean#L82) $\delta<1$. The rank increases by at least one, the entropy contribution is nonnegative, and $D\le f(T)\le\ln|\Lambda|/\chi$. Thus the [positive-mass conclusion](Retention.lean#L197) holds with the assumptions of the paper. For $V=T$ the [empty test set](Retention.lean#L101) suffices even when no word survives. [Full deletion](Retention.lean#L109) has cost one.

## The endpoint can fail

[The example](Endpoint.lean#L174) uses the same four equiprobable maps $x\mapsto(u+3v+x)/3$ as [§7.3](../paper.pdf#page=17), with independent fair bits $u,v$. Use the zero family as base and the full direction as target. The limiting minimum is $D=3\ln 2/(2\ln 3)$ and the target has score one. The [extension is strict](Endpoint.lean#L155). At $\delta=1/4$ the score test allows this target since $\ln 4/(4\ln 3)<D$.

Take equal word weights at lengths $1$ and $m\ge2$, and let $m\to\infty$. The mean length is $(m+1)/2$. Keep the first row intact. In the long row erase all words starting with the digit $(0,0)$ and the single word consisting entirely of $(1,1)$. These disjoint events have [combined conditional probability](Endpoint.lean#L78) $1/4+4^{-m}$. The [total cost](Endpoint.lean#L108) is

$$
       \frac{m(1/4+4^{-m})}{m+1}\le\frac14
       \qquad\text{since}\quad m4^{-m}\le\frac14.
$$

But the only row of length at least two [retains strictly less](Endpoint.lean#L125) than $3/4$. Even a weak lower bound at $\eta=1-\delta$ is therefore false in general. This is a failure of the prescribed survival fraction. The row still supplies witnesses for large $m$.

## Taking the two infima after changing the denominator

Use the notation of the [window note](../centre/README.md). Put $K=n+L$. In a nonempty window write $Z$ for the letter mass, $W$ for the visit mass and $z>0$ for a replacement denominator. Only the entropy term changes. For every compatible candidate the [score error](Stability.lean#L69) is at most

$$
                 e=\frac{\ln|\Lambda|}{\chi}\left|\frac Zz-1\right|.
$$

The [first infimum](Stability.lean#L29) changes by at most $e$. The [second infimum](Stability.lean#L40), over maxima of pairs of distinct candidates, has the same bound. A tie between two distinct minimizers counts twice. Taking a maximum preserves the uniform error, and taking an infimum does too. Attainment of the perturbed infimum is unnecessary. A margin greater than $2e$ between a winner and every competitor protects that choice.

The [stability theorem](Stability.lean#L101) passes these conclusions to the limit, including eventual identification when the limiting minimizer is unique.

* For [$z=KW$](Stability.lean#L133), assume $K\to\infty$ and eventually nonempty windows. The width need not diverge.
* For [$z=K L^2\pi_s\pi_t$](Stability.lean#L143), assume $L\to\infty$. The central length may be zero.

## Verification

From the root of the Lean 4.29.0 repository after building OneStatePair, run

~~~sh
bash papers/one-state-pair/margins/verify.sh
~~~

The script compiles the earlier Centre module, the three additions, and the audit in an isolated directory. It checks the 26 theorem types, their axiom lists and four dependency paths. The default kernel replay covers those modules over the existing library. Pass `--fresh` to replay the dependency closure of AuditMargins in a fresh kernel.

Axel Hu sponsored the work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
