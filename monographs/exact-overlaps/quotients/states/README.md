# Sparse witnesses and exact recovery with countably many common states

[Dimension theorem](../../revision-2026-12-26/README.md) · [Lean from the original inputs](Retained.lean#L1158) · [Deletion theorem](Retained.lean#L394) · [Finite recovery](Retained.lean#L967) · [Certificate](Retained.lean#L1114) · [Verification](#verification)

A common state is visible from either side of a cut in a stationary process. There may be countably many states and their entropy may be infinite. Can finitely many exact word coincidences still identify an optimal family of quotient kernels?

In fact they identify **every family whose score is less than one unit above the minimum**. Every sufficiently long word length works. Even after discarding a small event that depends on the entire path, the two words in each test can be required to occur with positive mass among the remaining paths. In particular the open band contains at most countably many families. The strict endpoint matters.

A second result concerns finding the family. Under uniqueness, retaining a sufficiently large **fixed** finite set of endpoint states works for all sufficiently long blocks. We also give an explicit test for the winner at a specified future length.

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

**Why the endpoint is strict.** Consider the four maps $x\mapsto(x+a)/5$ on the plane with $a\in\{0,1\}^2$, taken independently with equal probabilities. There is one common state and $T=0$. The length-$n$ translations are distinct by base-five uniqueness, so $f(0)=\log 4/\log 5<1$. Every nonzero subspace costs at least one, hence $D=f(0)$. Each line of irrational slope avoids every nonzero difference of word translations, since these have rational coordinates. Its rate is still $\log 4$, so its score is exactly $D+1$. All these lines are compatible, and none can be forced by coincidences. This sharpness example is a direct argument on paper.

## A finite search with a fixed endpoint box

Keep the first $k$ labels at each endpoint. A word may leave the box in between. Define

$$
 C_{n,k}(V)=h(V)-h(T)+
 \frac{1}{n\chi}\sum_{i,j<k} \Pr(S_0=i,S_n=j)
 H(Y_n(V)\mid S_0=i,S_n=j).
$$

Skip zero-mass terms and keep the original weights. In the [finite table](Retained.lean#L443) record the pair of labels and the representative on the retained rows, with one null symbol outside. Subtract the entropy of the pair tag, which is also null outside. This implements exactly the weighted sum above.

Apply the greedy construction with the discarded event that an endpoint lies outside the box. It [compresses any family](Retained.lean#L935) to a subfamily with the same retained entropy. Thus the [finite list](Retained.lean#L895) of least solutions to the sparse tests suffices for [exact minimization](Retained.lean#L952). Every finite minimizer belongs to that list, since a proper subfamily with the same entropy would cost strictly less. With $N=k^2 M^{2n}$ and $d=\dim E_s-h(T)$, counting lists gives at most $\sum_{a=0}^{\min(d,N)}\binom Na$ candidates.

To exclude any one specified family, add for each candidate one compatible strict extension of smallest possible rank, if one exists. Suppose the compressed family is the excluded one. The original competitor is then a strict extension. The added extension has rank at most that of the competitor, and its entropy is at most that of the compressed family. Thus [at most twice the list](Retained.lean#L1020) suffices [after an exclusion](Retained.lean#L1029). Excluding a first winner gives the second value, counting ties, whenever there are two families.

This is a finiteness statement. To run the search one needs the supports, compatibility relations, their least extensions, exact tests and the finite joint probabilities. For a finite state graph one can transport the test displacements to the root along fixed paths. Close their span and the base space under the edge maps transported back to that root. Each strict enlargement increases rank, so this process stops. With an infinite graph one needs a way to compute the corresponding invariant spans. Neither the finite list nor the use of finitely many endpoint labels implies that a common state is readable from a finite window of letters.

### Why a fixed box suffices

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

Choose $K$ so that the tail term is less than a quarter of this gap for $k\ge K$. For large $n$ the tag term is uniformly small for $k\le n$, and the unconditional upper estimate at $L$ is close to $D$. Hence [all sufficiently close finite competitors](Retained.lean#L849) lie in $[L,U]$. In particular, if the minimizer $V$ is unique, then [for some $\epsilon>0$](Retained.lean#L967), for every large $n$ and every $K\le k\le n$,

$$
 V\text{ is on the finite list},\qquad
 C_{n,k}(V)+\epsilon<C_{n,k}(W) \quad(W\ge T,\ W\ne V).
$$

One can fix $k=K$ for good. This identifies the winning family. It does not assert that truncating to a fixed box preserves its limiting numerical score.

## A certificate for future lengths

Suppose $b$ is a known lower bound on the larger score of any two distinct families above $T$. One may [always take $b=1$](Retained.lean#L1096) since at least one of the two has rank strictly above the base. Compute a candidate $V$ with

$$
 A=C_{n,k}(V)+e_{n,k}<b.
$$

Then $V$ is the unique limiting minimizer. Furthermore, at **any** length $m\ge1$ and box size $j$ satisfying

$$
 A + \frac{(m\bmod n)\log M}{m\chi} + e_{m,j}< b,
$$

the same family wins strictly. At multiples of $n$ the middle term vanishes. This [certificate](Retained.lean#L1114) needs a bound on the limiting competition. A gap in a single finite list does not supply that bound.

For the proof, write $m=qn+r$ with $0\le r<n$. Concatenate $q$ canonical spellings of length $n$ and $r$ literal letters. The substitution lemma of the monograph ensures that this is a spelling of the whole block on its endpoint quotient. The retained pair tag and [any valid spelling](Retained.lean#L503) determine the retained table. Stationarity and the entropy bound for a tuple [give](Retained.lean#L540)

$$
  m\chi(C_{m,j}(V)-h(V)+h(T))\le q H(Y_n(V))+r\log M .
$$

Thus $C_{m,j}(V)\le A+r\log M/(m\chi)$ [at every length](Retained.lean#L1084). For each competitor $W\ne V$, its score is at least $b$ and at most $C_{m,j}(W)+e_{m,j}$. This proves the test.

## Verification

Run from the repository root with the pinned Lean 4.29.0 dependencies.

```bash
lake build CutOverlaps
bash monographs/exact-overlaps/quotients/states/verify.sh
```

[The script](verify.sh) compiles the parent quotient module and [the extension](Retained.lean) in a fresh directory, checks [36 statements and their axioms](AuditRetained.lean) and replays the import closure with Lean's kernel. The declaration audit covers 366 declarations including 273 proof constants across those two modules. The extension contributes 117 declarations including 81 proof constants. The only allowed axioms are `propext`, `Quot.sound` and `Classical.choice`.

The Lean results include the sparse deletion theorem, countability, finite search, exclusion, trapping, strict recovery and the future-length test. The sharpness example, the binomial count and the discussion of how to compute invariant spans are explanatory arguments outside the formalization.

Axel Hu sponsored the work. AI systems carried out the research, writing and formalization. No human authorship is claimed.
