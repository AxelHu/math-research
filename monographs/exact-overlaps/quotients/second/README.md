# Second values and late changes of the optimal quotient

[Optimal quotient directions](../README.md) · [Theorem 1.3.1](https://hexagonmath.org/pdf/2612.06322v1#page=13) · [Main Lean statement](Competition.lean#L652) · [Counterexample](Delayed.lean#L837) · [Verification](#verification)

How long should one trust a finite search that keeps returning the same answer? In a fixed four-map example, every length has a unique winner. The first $5N$ lengths give the wrong kernel and all lengths from $6N$ onward give the right one. Only the line defining the quotient varies with $N$. The gap between the best and second limiting scores stays fixed and positive.

We first compute a second value and show why it detects uniqueness. The later example explains the distinction between a limiting gap and a verified bound on the time to recovery.

## The finite search after excluding one kernel

Use the notation and hypotheses of the [preceding note](../README.md). Thus $E$ is a finite-dimensional real inner product space, the maps are contracting similarities $x\mapsto b_i+r_iU_i x$ with positive ratios, and the attractor affinely spans $E$. The finite alphabet has $q$ letters. Each letter has positive probability under a stationary law whose independent splice is absolutely continuous with respect to that law. Put $\chi=\mathbb E[-\log_2 r_i]$. Fix a proper invariant base $T$ and put $m=\dim E-\dim T$.

Let $\mathcal I$ be the invariant subspaces containing $T$. For $V\supseteq T$ write

$$
 C_n(V)=\dim V-\dim T+\frac{H(\pi_V\circ F_n)}{n\chi}.
$$

Here $F_n$ is the random product, $n\ge1$, and the label is the entire map with its output taken modulo $V$. For $V\in\mathcal I$ put $F(V)=\lim_n C_n(V)$. Subadditivity gives $C_n(V)\ge F(V)$. The minimum $a_n$ on $\mathcal I$ is also the minimum of the Haar average $\bar C_n$ over all planes containing $T$. It tends to the dimension $D=\min_{\mathcal I}F$ of the projected measure.

The original finite list $\mathcal L_n$ uses at most $m$ pairs of words. Starting with $T$, adjoin all the displacement vectors of the chosen pairs and then take the least invariant extension. Enlarge this list as follows.

* For each $Y\in\mathcal L_n$ other than $E$, choose one invariant strict superspace $Y^+$ of smallest possible dimension. These choices depend only on the rotations and $Y$.
* Add the chosen planes and remove duplicates. Denote the resulting set by $\mathcal P_n$. Its size is at most $2q^{2nm}$. This is a bound on the number of candidates. It does not assert the availability of exact tests for arbitrary real input data.

**Exclusion principle.** For any forbidden plane $X$, the minimum over $\mathcal I\setminus\{X\}$ is attained in $\mathcal P_n\setminus\{X\}$.

Indeed, take any allowed $V$. If $V\in\mathcal L_n$, it already works. Otherwise collapse its length-$n$ collision table as in the preceding note. This produces $Y\in\mathcal L_n$ strictly contained in $V$ with the same entropy. Now $\dim Y^+\le\dim V$. Passing from $Y$ to $Y^+$ can only decrease entropy, so both $Y$ and $Y^+$ cost at most $C_n(V)$. At least one of these distinct planes survives exclusion. See [dominates and avoid](Competition.lean#L88).

**Why the extra planes matter.** Take the four vertices of the unit square as fixed points. Use homotheties with ratios $1/8,1/9,1/10,1/11$, the uniform independent source and $T=0$. The difference of any two distinct letters is onto. Hence $\mathcal L_1=\{0,E\}$. Their costs are $a=2/\chi$ and $2$. Every line retains both bits, so its cost is $1+a<2$ since $\chi\ge3$. The original list misses the second value. The zero plane is the unique winner at every length and in the limit. See [first_list](Competition.lean#L867), [missed](Competition.lean#L896) and [always](Competition.lean#L960).

## A gap that detects uniqueness

Define the second value by taking two **distinct planes**, so a tie for first place has zero gap. Set

$$
 b_n=\min_{V\ne W\in\mathcal P_n}\max\{C_n(V),C_n(W)\},
 \qquad
 B=\inf_{V\ne W\in\mathcal I}\max\{F(V),F(W)\}.
$$

The notation $V\ne W\in S$ means that both planes belong to $S$ and they are different. The base is proper, so $\mathcal I$ contains both $T$ and $E$.

The same $b_n$ results if the minimum runs over all of $\mathcal I$. Given a pair, replace the first member by one of at most the same cost avoiding the second, then replace the second avoiding the new first. Thus $b_n\ge B$. Conversely, the two scores of any fixed distinct invariant pair approach the two limiting scores. Taking the infimum over such pairs gives

$$
 b_n\longrightarrow B,\qquad
 \inf_{n\ge n_0}b_n=B\quad(n_0\ge1),\qquad
 b_n-a_n\longrightarrow B-D.
$$

There is no need to assume that a second limiting plane attains the infimum. See [second_scan](Competition.lean#L163), [second_limit](Competition.lean#L203) and [barrier_formula](Competition.lean#L497).

**The limit of the finite gaps is positive if and only if the limiting optimum is unique.** Two different minimizers immediately imply $B=D$. Conversely, the finite-height submodularity argument of [limit_gap](../Quotients.lean#L1113) places all sufficiently good invariant competitors between the least and the greatest optimum. At uniqueness these endpoints coincide. Thus every different kernel costs at least $D+\delta$ for some fixed $\delta>0$. See [gap_iff](Competition.lean#L221).

## The gap also controls directions without invariance

Let $X\in\mathcal I$ attain $a_n$, let $j=\dim X-\dim T$ and put $e(V)=\bar C_n(V)-a_n$. For every $V\supseteq T$ with $V\ne X$,

$$
 b_n-a_n\le \max\{j,m-j\}\,e(V).
$$

Here $b_n$ is still the second **invariant** value. There are more precise bounds on the two sides. If $X\not\subseteq V$, then $b_n-a_n\le j\,e(V\cap X)$. If $V\not\subseteq X$, then $b_n-a_n\le (m-j)e(V+X)$. The two excesses sum to at most $e(V)$ by submodularity.

For the first bound, intersect the rotated copies of $V\cap X$. Their intersection is invariant and strictly smaller than $X$. Starting with one copy, at most $j-1$ strict drops can occur before reaching $T$. A further copy costs at most its own excess by submodularity and nonnegativity of the excess at the join. A finite sequence of strict drops suffices, since one can add another copy whenever the current intersection is too large. The second bound follows by forming the sum of the rotated copies of $V+X$. This time there are at most $m-j-1$ strict increases. See [split_bound](Competition.lean#L371) and [robust](Competition.lean#L402).

Consequently $a_n<b_n$ holds exactly when $\bar C_n$ has a unique minimizer on all test planes. At equality the two distinct minimizing invariant planes really exist, by finiteness of the enlarged list. See [single_iff](Competition.lean#L441).

## A conditional recovery bound

Suppose there is an independently justified lower bound $L\le B$. For example, any lower bound on the dimension jump to a strict invariant extension of $T$ works, so one can always use $L=1$. Indeed, in any distinct pair at least one member strictly contains $T$ and entropy is nonnegative. See [barrier_rank](Competition.lean#L616).

Suppose for one $X\in\mathcal I$ and one length $k\ge1$ that $a=C_k(X)<L$. This identifies $X$ as the only limiting optimum and the only minimizer of the averaged score at length $k$. Otherwise two distinct invariant planes would have limiting costs below $B$, or a finite tie would force $b_k<B$. In fact uniqueness in the limit is equivalent to $a_k<B$ for some $k$.

Take any positive integer $s$ satisfying

$$
 s(L-a)>\max_{1\le r\le k}r\big(C_r(X)-a\big).
$$

Then **every** length $n\ge s$ has $X$ as its sole minimizer, even among all averaged directions. To see this, successively remove blocks of length $k$ from $n$, leaving a positive remainder $r\le k$. Subadditivity gives $n(C_n(X)-a)\le r(C_r(X)-a)$. Thus $C_n(X)<L$ and the same identification applies. See [certify](Competition.lean#L469), [certified_iff](Competition.lean#L510) and [cutoff](Competition.lean#L576). An observed $b_k$ is an upper bound for $B$. It cannot be used as the required lower bound on that basis alone.

## One fixed system can switch arbitrarily late

Take the uniform independent source on the four maps $(x,y)\mapsto((x+u)/3,(y+v)/3)$ for $u,v\in\{0,1\}$. All rotations are trivial. Put $\chi=\log_2 3$, and fix an integer $N\ge1$. The line $T_N$ has normal $(1,3^N)$. Only $T_N$ and $E$ contain $T_N$.

For a length-$n$ word let $U,V$ be the base-three integers with digits given by its two coordinate strings. The output product modulo $T_N$ is completely identified by $U+3^N V$. No carries occur. When $n>N$ there are two outside strings of $N$ independent bits each. In the middle, $n-N$ disjoint pairs of bits are read as their sums. These have probabilities $1/4,1/2,1/4$ and entropy $3/2$ bits. For $n\le N$ all $2n$ bits remain visible. Therefore

$$
 H_n=\tfrac32 n+\tfrac12\min(n,N),\qquad
 C_n(T_N)=\frac{H_n}{n\chi},\qquad C_n(E)=1.
$$

The limit has unique kernel $T_N$, dimension $3/(2\chi)$ and second value $1$. At the first $N$ lengths the unique winner is $E$ with gap $2/\chi-1$. There is exactly one switch. Put $\tau=2\chi-3$. The finite winner is $E$ if $n\tau<N$ and $T_N$ if $n\tau>N$. Equality is impossible since $3^{2n}\ne 2^{3n+N}$. The inequalities $2^{19}<3^{12}$ and $3^5<2^8$ give $1/6<\tau<1/5$. Thus the first $5N$ answers are wrong, and every answer starting at $6N$ is right. See [all_prices](Delayed.lean#L386), [crossover](Delayed.lean#L627) and [late_switch](Delayed.lean#L837).

Even the entire collision partitions on an arbitrary finite prefix can agree. Take the fixed reference line with normal $(1,\chi)$. Irrationality makes $U+\chi V$ injective on pairs of integers. At all lengths its cost is $2/\chi>1$, so the full plane is its unique optimal kernel and the projected dimension is one. The partitions through length $N$ are identical to those for $T_N$. Hence no finite prefix at this reference line determines the projected dimension among lines with a unique optimum. This limitation concerns the partitions alone. A method that uses the numerical direction has more information. See [same_table](Delayed.lean#L739), [indistinguishable](Delayed.lean#L804) and [no_finite_prefix](Delayed.lean#L822).

## Verification

Use Lean 4.29.0 and the locked dependencies in the repository. Run the following commands from the repository root. The first two can be skipped if the parent library has already been built.

~~~bash
lake exe cache get
lake build CutOverlaps
bash monographs/exact-overlaps/quotients/second/verify.sh
~~~

The [script](verify.sh) builds [Quotients](../Quotients.lean), [Competition](Competition.lean) and [Delayed](Delayed.lean) in a fresh directory under `.lake`. It replays the three modules against their imports. [AuditCompetition](AuditCompetition.lean) checks the declarations of all three modules for safety and axiom dependencies and prints the types of the principal statements. The two new modules contain 220 declarations including 183 proof constants. The totals with the preceding supplement are 469 and 375. The checks use only `propext`, `Quot.sound` and `Classical.choice`.

For an independent finite check, run `python3 monographs/exact-overlaps/quotients/second/enumerate_products.py` with Python 3.10 or later. The [script](enumerate_products.py) enumerates integer labels directly and recovers the entropy from their multiplicities. It checks all 130 pairs of lengths $0$ through $9$ and delays $0$ through $12$, then compares integer powers at the first switch for delays $1$ through $256$. An optional `--tables` argument names a new directory for the results.

The note extends the [26 December revision](../../revision-2026-12-26/README.md) independently of its 89 numbered statements. The text and proofs were prepared by Codex in the project directed by Axel Hu. No human authorship is claimed.
