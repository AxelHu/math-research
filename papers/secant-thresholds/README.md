<!-- 179 geometry -->
# Secant tests at a fixed lower Lipschitz threshold

AxelHu, with Codex · Preprint 179 · [PDF](paper.pdf) · [TeX](paper.tex)

For a self-similar set $X$ and a nonempty compact family $K$ of linear maps, require every secant $x-y$ of a subset to satisfy $\|P(x-y)\|\ge c\|x-y\|$ for every $P\in K$. Write $M(c,t)$ for the largest cardinality of such a subset separated by at least $e^{-t}$, and $b(c)$ for the supremum of its possible Ahlfors regular dimensions. Both inequalities include equality. The maximum is at least one.

## Results

**Proposition 1.** Every finite table can be repeated with any fixed smaller constant $0<a<c$. The rotation is corrected separately along each path, and child weights are chosen to give the two regularity bounds even when the contractions vary. Hence

$$
b(c)\ \le\ \liminf_{t\to\infty}\frac{\log M(c,t)}t\
\le\ \limsup_{t\to\infty}\frac{\log M(c,t)}t\
\le\ b(c-),\qquad b(c-)=\inf_{0<a<c} b(a).
$$

Thus the limit equals $b(c)$ outside a countable set of possible left jumps.

**Theorem 2.** A closed symmetric set of directions can be used directly as the secant test. Suppose its inverse rotations by words give finitely many states. At log scale $t$, stop words at their first duration at least $t$, using only the empty word at zero. Write $B(t)$ for the largest number of distinct stopped cylinder sets meeting a closed ball of radius $e^{-t}$. Equal sets count once. If $\log B(t)=o(t)$, the finite-table exponent $L$ exists. A single compact admissible subset has Hausdorff, packing and both box dimensions $L$. Bounded $B$ gives positive $L$-dimensional Hausdorff measure as well. Endpoint Ahlfors regularity is left open by this argument.

**Theorem 3.** On one strongly separated planar two-map system of dimension $d=\log 2/\log 100$, take any $0\le\alpha\le\beta<1-\epsilon<1$. There is a countable compact family of positive definite matrices as close to the identity as prescribed. At $c=1$ the four terms of Proposition 1 are $0,\alpha d,\beta d,b(1-)$, with $(1-\epsilon)d\le b(1-)<d$. For $0<\alpha<\beta$ every comparison is strict. One compact admissible subset realizes the lower rate in Hausdorff and lower box dimension and the upper rate in packing and upper box dimension.

## Lean coverage

[Library](../../formal/SecantThresholds.lean) · [Statements](Statement.lean) · [Axiom audit](Audit.lean)

The Lean module `SecantThresholds` proves the integer-time part of Theorem 2 on a nonempty compact metric space. Its input `Orbit X J` consists of pair relations indexed by states, a base state, finite covers by sets at each integer scale and three geometric bounds.

* At integer time $m$, every closed $e^{-m}$-ball centred in $X$ meets at most $B(m)$ cover sets.
* On each set of that cover, pairs passing one test can be pulled back to pairs passing another test, increasing their distance by at least $e^m$.
* Each state has a map into the base test retaining at least $e^{-C}$ times each accepted distance, with a single integer $C$.

In the paper one takes $J$ to be the finite orbit. Choose one word for each distinct stopped set and use its inverse there, extending the inverse arbitrarily on the complement. For a state $U_u^{-1}\mathcal D$, the map $S_u$ sends it back to the base test. Take $C$ to bound the durations of the chosen state representatives. The uniform delay is sufficient for the integer counting result. Finiteness is used again in the paper to choose one fixed state along a subsequence.

| Step | Lean declarations |
| --- | --- |
| Finite optimum from compactness and a maximal coarse subtable | `bounded_sizes`, `attained`, `coarse_cover` |
| Pullback and counting, allowing overlaps | `Orbit.cylinder_bound`, `Orbit.ball_bound`, `Orbit.subproduct` |
| Comparison with the base state | `Orbit.M_le_A`, `Orbit.A_le_shift` |
| Fixed-block iteration, convergence and transfer of the rate | `fixed_block`, `rate_limit`, `delayed_limit`, `Orbit.limits` |
| Simultaneous empirical bounds at arbitrarily late records | `late_record`, `record_ratio`, `Orbit.record_tables` |

Here $A(n)$ is the maximum over all tests and $M(n)$ is the maximum for the base test. Both are defined by optimizing actual finite tables. From $\log B(n)/n\to0$, Lean derives their common log growth rate

$$
 L=\inf_{k\ge1}\frac{\log A(k)+\log B(k)}{k}.
$$

For every $0\le s<L$ and every $N$, a maximizing table $T$ at some $t>N$ satisfies $\#(T\cap\overline B(x,e^{-m}))/\#T\le B(m)e^{-sm}$ simultaneously for all $x\in X$ and integers $0\le m\le t$.

The paper supplies the similarity-system interpretation, interpolation to real times, weak-limit and dimension arguments, Proposition 1 and the entire planar example. The formal module has no dependency on another paper's Lean code.

## Verification

Use Lean 4.29.0 with matching built Mathlib dependencies on `LEAN_PATH`. From the directory containing `formal` and `papers` run

~~~bash
set -eu
out=$(mktemp -d)
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$LEAN_PATH"
(cd formal && lean -j1 -t0 -DwarningAsError=true -o "$out/SecantThresholds.olean" SecantThresholds.lean)
lean -j1 -t0 -DwarningAsError=true papers/secant-thresholds/Statement.lean
lean -j1 -t0 -DwarningAsError=true papers/secant-thresholds/Audit.lean
leanchecker -v SecantThresholds
~~~

The audit checks all 76 declarations of this module, including 47 proof constants. It rejects new axioms, unsafe or partial declarations, and any transitive axiom other than `propext`, `Classical.choice` or `Quot.sound`. It also prints dependencies for 32 named theorems. The paper builds with pdfLaTeX in three passes.
