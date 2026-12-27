# Sparse witnesses and exact recovery with countably many common states

[Dimension theorem](../../revision-2026-12-26/README.md) · [Lean from the original inputs](Retained.lean#L1158) · [Deletion theorem](Retained.lean#L394) · [Finite recovery](Unbounded.lean#L174) · [Both scores](Unbounded.lean#L127) · [Certificate](Seams.lean#L542) · [Verification](#verification)

A common state is visible from either side of a cut in a stationary process. There may be countably many states and their entropy may be infinite. Can finitely many exact word coincidences still identify an optimal family of quotient kernels?

In fact they identify **every family whose score is less than one unit above the minimum**. Every sufficiently long word length works. Even after discarding a small event that depends on the entire path, the two words in each test can be required to occur with positive mass among the remaining paths. In particular the open band contains at most countably many families. The strict endpoint matters.

A second result concerns finding the family. Under uniqueness, retaining a sufficiently large **fixed** finite set of endpoint states works for all sufficiently long blocks. As both the word length and the number of retained states tend to infinity, the first two scores and their gap converge with no constraint on the relative speeds. We also give a test for the winner at a specified future length.

The [one-pair theorem](../../../../papers/one-state-pair/README.md) goes further. Choose any two active states and keep just their conditional word law at each admissible length. The first two scores converge, and the deletion bound can be expressed as a fraction of that row.

## Setting

Use the common states of Theorem 1.3.2 in [Exact overlaps and dimension](../../revision-2026-12-26/paper.pdf). The maps on a finite-dimensional real inner product space are $f_a(x)=b_a+r_a U_a x$, with $0<r_a<1$ and $U_a$ orthogonal. The stationary ergodic law $\mu$ on the two-sided shift over the finite alphabet $\Lambda$ satisfies $\mu\ll\mu^-\otimes\mu^+$ at the cut. Write $M=|\Lambda|$ and $\chi=\mathbb E[-\log r_{a_0}]$. We use natural logarithms. The Lean implementation measures entropy in bits and multiplies rates by $\log 2$ before dividing by $\chi$.

Write $S_t$ for the maximal common variable of the completed past and future at time $t$, using the same labelling at every time. For an active label $i$, let $L_i$ be the affine hull of the support of the coding point conditional on $S_0=i$ and $E_i$ its direction space. A family $V$ consists of linear subspaces $V_i\subseteq E_i$, with $U_a V_j=V_i$ on every positive edge $(i,a,j)$. We set the spaces at inactive labels to zero. Order the families by inclusion. For a fixed active state $s$ put $h(V)=\dim V_s$. Ergodicity connects every pair of active states by a positive path. Transport along the path shows that the rank does not depend on $s$ and that strict inclusion [strictly increases the rank](Retained.lean#L249).

Fix a compatible base family $T$. For $V\ge T$ define

$$
 f(V)=h(V)-h(T)+R(V)/\chi,\qquad D=\min_{W\ge T} f(W).
$$

Here $R(V)$ is the entropy rate of the quotient maps given the two endpoints. At length $n$, choose one canonical word in each exact class for each pair of endpoints. Denote the resulting word-valued report by $Y_n(V)$. The rate theorem gives

$$
 R(V)=\lim_n \frac{H(Y_n(V)\mid S_0,S_n)}{n}
     =\lim_n \frac{H(Y_n(V))}{n}
     =\inf_{n\ge1}\frac{H(Y_n(V))}{n}.
$$

The [relative theorem](Retained.lean#L1141) identifies $D$ with the Hausdorff dimension of the conditional coding measure at $s$ projected along $T_s$. At the zero family the [original-input theorem](Retained.lean#L1158) gives the dimension of the full coding measure. The score of an arbitrary competitor is a term in a minimum. It need not be the dimension of a projection.

## Positive witnesses after deletions

A [test](Retained.lean#L243) specifies endpoints $(i,j)$ and two words $u,v$ of the same length $n$. A family $W$ passes when

$$
 f_u(z)-f_v(z)\in W_i\qquad\text{for all }z\in L_j .
$$

Thus one checks an affine basis of $L_j$. Comparing translations alone could miss a difference in linear parts. Given a discarded event $B$, require that each of the two words, jointly with these endpoints, has [positive mass outside $B$](Retained.lean#L289). The two events need not have equal probabilities.

**Theorem.** Fix $V\ge T$ and $\delta\ge0$ such that

$$
 f(V)+\delta\log M/\chi<D+1.
$$

For all sufficiently large $n$, for **every** measurable $B$ with $\mu(B)\le\delta$, there is a set of at most $h(V)-h(T)$ such tests at length $n$ for which $V$ is the [least family above $T$ passing the tests](Retained.lean#L388). The length threshold may depend on $V$ and $\delta$. The tests may depend on $n$ and $B$.

**Proof.** For any finite list passed by $V$, minimize the rank among the families above $T$ passing the list. Intersect a minimum-rank family with any other admissible one. The intersection is still compatible and passes the list, so strict increase of rank shows that the minimum-rank family is the least. Starting with no tests, add any available coincidence of $V$ missed by the current least family. Each addition increases the rank. The [greedy construction](Retained.lean#L194) stops at a family $W\le V$ passing every coincidence of $V$ on the retained data, at a cost of at most $h(W)-h(T)$ tests.

Given the endpoints, $Y_n(V)$ determines $Y_n(W)$ on the retained event, up to null sets. Use a flag, and transmit $Y_n(W)$ itself on the discarded event. The [entropy cost](Retained.lean#L98) gives

$$
 H(Y_n(W)\mid S_0,S_n)
 \le H(Y_n(V))+\log 2+\mu(B)n\log M .
$$

We need uniformity in $W$, which can change with $n$. Number the states by nonnegative integers and set $\rho_\ell=\Pr(S_0\ge\ell)$. Truncating the endpoints to the first $\ell$ labels [bounds the difference](Retained.lean#L121) between unconditional and conditional entropy by $\ell^2+1+2\rho_\ell n\log M$ nats. First fix $\ell$ large and then take $n$ large. For any $b>f(V)+\delta\log M/\chi$ the [resulting estimate](Retained.lean#L361) is

$$
 f(W)+h(V)-h(W)<b.
$$

Take $b=D+1$. A strict inclusion would cost at least one whole dimension while $f(W)\ge D$. Therefore $W=V$. This proves the theorem.

With $\delta=0$, each family in the open band is the least solution to some finite list of tests. There are countably many such lists, which gives [countability](Retained.lean#L411). For an optimal family the deletion condition reduces to $\delta\log M<\chi$.

**Why the endpoint is strict.** Consider the four maps $x\mapsto(x+a)/5$ on the plane with $a\in\{0,1\}^2$, taken independently with equal probabilities. There is one common state and $T=0$. The length-$n$ translations are distinct by base-five uniqueness, so $f(0)=\log 4/\log 5<1$. Every nonzero subspace costs at least one, hence $D=f(0)$. Each line of irrational slope avoids every nonzero difference of word translations, since these have rational coordinates. Its rate is still $\log 4$, so its score is exactly $D+1$. All these lines are compatible, and none can be forced by coincidences. The [formal example](Sharp.lean#L369) proves the Hausdorff dimension statement for this fixed source and system. Its [uncountable subfamily](Sharp.lean#L398) admits only diagonal tests on realizable endpoint pairs, even after deletion of an arbitrary event. This shows sharpness at zero deletion cost.

## A finite search with a fixed endpoint box

Keep the first $k$ labels at each endpoint. A word may leave the box in between. Define

$$
 C_{n,k}(V)=h(V)-h(T)+
 \frac{1}{n\chi}\sum_{i,j<k} \Pr(S_0=i,S_n=j)
 H(Y_n(V)\mid S_0=i,S_n=j).
$$

Skip zero-mass terms and keep the original weights. In the [finite table](Retained.lean#L443) record the pair of labels and the representative on the retained rows, with one null symbol outside. Subtract the entropy of the pair tag, which is also null outside. This implements exactly the weighted sum above.

Apply the greedy construction with the discarded event that an endpoint lies outside the box. It [compresses any family](Retained.lean#L935) to a subfamily with the same retained entropy. Thus the [finite list](Retained.lean#L895) of least solutions to the sparse tests suffices for [exact minimization](Retained.lean#L952). [Every finite minimizer](Census.lean#L116) belongs to that list, since a proper subfamily with the same entropy would cost strictly less. With $N=k^2 M^{2n}$ and $d=\dim E_s-h(T)$, [counting lists](Census.lean#L50) gives at most $\sum_{a=0}^{\min(d,N)}\binom Na$ candidates. The [test count](Census.lean#L38) includes impossible endpoints and diagonal pairs.

To exclude any one specified family, add for each candidate one compatible strict extension of smallest possible rank, if one exists. Suppose the compressed family is the excluded one. The original competitor is then a strict extension. The added extension has rank at most that of the competitor, and its entropy is at most that of the compressed family. Thus [at most twice the list](Census.lean#L76) suffices [after an exclusion](Retained.lean#L1029). Excluding a first winner gives the second value, counting ties, whenever there are two families.

This is a finiteness statement. To run the search one needs the supports, compatibility relations, their least extensions, exact tests and the finite joint probabilities. For a finite state graph one can transport the test displacements to the root along fixed paths. Close their span and the base space under the edge maps transported back to that root. Each strict enlargement increases rank, so this process stops. With an infinite graph one needs a way to compute the corresponding invariant spans. Neither the finite list nor the use of finitely many endpoint labels implies that a common state is readable from a finite window of letters.

### Comparing one block with its retained table

Let

$$
 e_{n,k}=\frac{\log(2(k^2+1))}{n\chi}+
 \frac{2\rho_k\log M}{\chi}.
$$

The [unconditional entropy bound](Retained.lean#L554) and the [opposite inequality](Retained.lean#L483) give

$$
 C_{n,k}(V)\le h(V)-h(T)+\frac{H(Y_n(V))}{n\chi}
 \le C_{n,k}(V)+e_{n,k}.
$$

Indeed the table and the erased report recover $Y_n(V)$. There are $k^2+1$ tags. The erased report costs at most one bit plus the price of one word on the omitted rows, whose total mass is at most $2\rho_k$. This gives a [uniform one-sided estimate](Retained.lean#L1074) $f(V)\le C_{n,k}(V)+e_{n,k}$. Consequently $C_{n,n}(V)$ [converges](Retained.lean#L798) to $f(V)$ for each fixed $V$.

The two tables for $U,V$ together determine the table for $U\cap V$, and either determines the one for $U+V$. Entropy submodularity and the rank identity imply [submodularity at finite length](Retained.lean#L743) and [in the limit](Retained.lean#L803). Apply the finite-height gap lemma from [Optimal quotient directions](../README.md). There are a least and a greatest minimizer $L,U$ and a positive gap outside the order interval $[L,U]$. Families between them need not all be minimizers.

### Paying once for a shared endpoint

The unconditional comparison above prices a single word in isolation. To bound the limiting score or another finite layer we can join adjacent blocks first. Write $M_i=S_i$ when $S_i<k$ and $M_i=\star$ otherwise. Let $B$ be the event that at least one of $M_0,M_n$ is $\star$. Define

$$
 a_{n,k}=\frac{H(M_n\mid M_0)}{n\chi}+\frac{\Pr(B)\log M}{\chi}.
$$

This uses the **joint law of the two separately clipped endpoints** under the original stationary measure. There is no Markov hypothesis. If that law is unavailable, the tail mass and the number of labels give the [comparison](Seams.lean#L519)

$$
 a_{n,k}\le \frac{\log(k+1)}{n\chi}+\frac{2\rho_k\log M}{\chi}
 \le e_{n,k}.
$$

Here is why the smaller allowance works. For any valid spelling $X$ of a block of length $n$, use the price $P(X)=H(M_n,X\mid M_0)$. In a concatenation the two records share the clipped state at their common boundary. Entropy submodularity subtracts its entropy once. Stationarity then gives [subadditivity of the price](Seams.lean#L276), even though adjacent blocks may be dependent.

For the canonical spelling, on retained rows the two marks give the true endpoints. On $B$ the word costs at most $n\log M$. The flag of $B$ is determined by the marks, so its entropy cancels in the [masked-word estimate](Seams.lean#L24). In particular,

$$
 P(Y_n(V))\le
 H(M_n\mid M_0)+n\chi\big(C_{n,k}(V)-h(V)+h(T)\big)+\Pr(B)n\log M .
$$

The [proof](Seams.lean#L336) works also at $\Pr(B)=0$ or $1$. At the output, any finite report determined by the true endpoints has [the same residual entropy](Seams.lean#L100) given the table as given its tag. On retained rows the tag already tells us the report. On omitted rows both table and tag are null. Thus, when bounding the output cost by [any valid spelling](Seams.lean#L141), we can condition its entropy on the initial mark without sending that mark. This also works when the output cutoff differs from $k$.

For $m=qn+r$, $0\le r<n$, concatenate $q$ canonical spellings and $r$ literal letters. The [finite bound](Seams.lean#L429) gives

$$
 m\chi\big(C_{m,j}(V)-h(V)+h(T)\big)
 \le qP(Y_n(V))+r\log M.
$$

Taking multiples of $n$ and passing to the limit yields the [first inequality](Seams.lean#L526) below. The [second](Seams.lean#L534) holds at every $m\ge1$ and every $j$.

$$
 \begin{aligned}
 f(V)&\le C_{n,k}(V)+a_{n,k},\\
 C_{m,j}(V)&\le C_{n,k}(V)+a_{n,k}+\frac{(m\bmod n)\log M}{m\chi}.
 \end{aligned}
$$

These inequalities use conditional prices. The previous bound for the unconditional entropy of a single spelling still uses $e_{n,k}$.

## Recovering both scores with unrestricted cutoffs

Write $D_{n,k}$ for the minimum of $C_{n,k}$ and $B_{n,k}$ for the [best score after removing a first winner](Census.lean#L161). For the second score assume at least two distinct families contain $T$. A tie between distinct families counts twice. The [two-family minimum](Census.lean#L187) is exact over the enlarged finite list. Its limiting counterpart is

$$
 B_*=\inf_{\substack{V,W\ge T\\ V\ne W}}\max\{f(V),f(W)\}.
$$

This definition does not require the infimum to be attained. It gives the [largest admissible lower bound](Census.lean#L215) for the certificate below.

[Enlarging the box](Seams.lean#L180) adds nonnegative weighted rows to the conditional cost. In particular, for every $\ell\le k$ the [first](Unbounded.lean#L44) and [second](Unbounded.lean#L51) estimates give

$$
 D\le D_{n,k}+a_{n,\ell},\qquad
 B_*\le B_{n,k}+a_{n,\ell}.
$$

So the cutoff used to price the error can be smaller than the one used to compute the scores. One may minimize this allowance over the smaller cutoffs. In particular, choose $\ell$ once so that the tail error is small and then take $n$ large. This bounds [the deficit uniformly over all competitors](Unbounded.lean#L59) for every $k\ge\ell$, with no upper restriction on $k$. For a fixed family the unconditional bound supplies the other side. Applying it to one minimizing family and one near-optimal pair proves

$$
 D_{n,k}\longrightarrow D,\qquad B_{n,k}\longrightarrow B_*,\qquad
 B_{n,k}-D_{n,k}\longrightarrow B_*-D
 \quad(n,k\to\infty).
$$

The [first](Unbounded.lean#L90), [second](Unbounded.lean#L107) and [gap](Unbounded.lean#L127) limits use the product order. No growth or monotonicity constraint links the two parameters. The numerical conclusion requires both parameters to tend to infinity. For example, the estimate at $\ell=k$ alone could be poor for a very rapidly growing cutoff.

By the [limiting gap criterion](Census.lean#L320), uniqueness is equivalent to $D<B_*$. Equivalently, the finite gaps have [one strictly positive lower bound](Unbounded.lean#L134) throughout some quadrant $n\ge N,\ k\ge K$. Merely seeing strict gaps at individual lengths does not give such a lower bound.

The [interval trapping result](Unbounded.lean#L154) also holds throughout a quadrant. In particular, if the limiting minimizer $V$ is unique, there are $\epsilon>0$ and $N,K$ such that for **every** $n\ge N$ and $k\ge K$,

$$
 V\text{ belongs to the finite list},\qquad
 C_{n,k}(V)+\epsilon<C_{n,k}(W) \quad(W\ge T,\ W\ne V).
$$

This [identification](Unbounded.lean#L174) holds even against competitors outside the list. One can fix $k=K$ for good if the aim is to identify the family. The limiting numerical value for a fixed cutoff may differ. With the original similarity inputs, [the relative theorem](Census.lean#L405) supplies the minimum required to apply the gap criterion.

## A certificate for future lengths

Suppose $b$ is a known lower bound on the larger limiting score of any two distinct families above $T$. One may [always take $b=1$](Retained.lean#L1096) since at least one of the two has rank strictly above the base. Compute a candidate $V\ge T$ with

$$
 A=C_{n,k}(V)+a_{n,k}<b.
$$

The limiting score of $V$ is below $b$, forcing every competitor to score at least $b$. Thus $V$ is the unique limiting minimizer. Furthermore, at **any** length $m\ge1$ and box size $j$ satisfying

$$
 A + \frac{(m\bmod n)\log M}{m\chi} + a_{m,j}< b,
$$

the [same family wins strictly](Seams.lean#L542) by the two bounds above. At multiples of $n$ the middle term vanishes. One may use the explicit upper estimates for the allowances throughout. The [earlier version](Retained.lean#L1114) uses $e$ instead of $a$. A finite gap on its own does not supply a lower bound on $B_*$ or an effective threshold for permanent recovery.

## Verification

Run from the repository root with the pinned Lean 4.29.0 dependencies.

```bash
lake build CutOverlaps
bash monographs/exact-overlaps/quotients/states/verify.sh
```

[The script](verify.sh) compiles the parent quotient module and five common-state modules in a fresh directory, checks [110 statements and their axioms](AuditRetained.lean) and replays the audit module with its import closure. The declaration audit covers 538 declarations including 413 proof constants. The only allowed axioms are `propext`, `Quot.sound` and `Classical.choice`.

The formalization includes the fixed four-map sharpness example, the binomial count, second-score recovery, the improved allowance and independent limits in length and cutoff. The discussion of computing invariant spans explains what extra data an implementation would require.

Axel Hu sponsored the work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
