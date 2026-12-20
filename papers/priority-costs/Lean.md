# Two finite obstructions for priority costs

[Paper](paper.pdf) · [Lean library](../../formal/PriorityCosts.lean) · [Standalone statements](Statement.lean) · [Axiom audit](Audit.lean) · [Flow certificates](../../tools/check_priority_costs.py)

This library verifies two obstructions at order two and equal heights. All square roots are real. All enclosures use inequalities between exact rationals proved by squaring. No numerical output or flow certificate is an input to Lean.

## Eight labels

A coordinate $i$ counts the labels after a given label. The exchangeable load with mass $a_k$ per particular $k$-set is

$$
L_i = \sum_{j=0}^{7}\binom{i}{j}a_{j+1}.
$$

[Eight](../../formal/PriorityCosts/Eight.lean) recovers $a_3=L_0-2L_1+L_2$. For the unconstrained vector $g$ from Section 2, this expression is $\rho$, with

$$
-2818365278/10^{12}<\rho<-2818365277/10^{12}.
$$

Hence no such load with $a_3\ge0$ equals $g$. For the corrected vector $B$ the third mass vanishes, and every vector $L$ with nonnegative third mass satisfies

$$
\|L-g\|_2^2\ge \|L-B\|_2^2+\rho^2/6,\qquad
\|B-g\|_2^2/8=\rho^2/48.
$$

## Nine labels

The ranks of a permutation are counted from the end, starting at zero. The first contact with a nonempty set is its maximum reverse rank. Let $T_3$ be the set of the last three labels. For distinct triples $I,A$ and a six-set $J$ containing $I$, assume that every nonempty set $S$ satisfies the center equations

$$
\sum_\omega p_\omega B_{\mathrm{first}(\sigma_\omega,S)}
 =\sqrt{|S|}+(m_3-t)1_{S=I}+t1_{S=A}+m_6 1_{S=J}.
$$

Here $B$ denotes the nine-label center indexed by reverse rank. The index set of orders is any finite type. Neither a sign condition nor normalization is needed for the following identity in [Nine](../../formal/PriorityCosts/Nine.lean).

$$
\Delta_6\sum_{\omega:T_3(\sigma_\omega)=I} p_\omega=t-\eta,
\quad \Delta_6=B_3-B_2>0,\quad
\eta=\frac{83m_3-64m_6-\Delta_6}{84}.
$$

At $t=0$ the forced sum lies strictly between $-1657202416/10^{12}$ and $-1657202415/10^{12}$. For nonnegative weights this is impossible. Such weights require $t\ge\eta$ with $0<\eta<m_3/2$. At $t=\eta$ every order ending in $I$ has weight zero.

[Tail](../../formal/PriorityCosts/Tail.lean) and [Projection](../../formal/PriorityCosts/Projection.lean) isolate the tail weight by alternating over all supersets of $I$. [Orders](../../formal/PriorityCosts/Orders.lean) identifies the resulting score with the first contact of an actual permutation. [Centers](../../formal/PriorityCosts/Centers.lean), [Radicals](../../formal/PriorityCosts/Radicals.lean) and [Bounds](../../formal/PriorityCosts/Bounds.lean) give the formulas for the centers, the alternating radical identity and its strict bounds. The concrete examples use $I=123$, $A=124$ and $J=123456$, with label $0$ standing for the ninth label.

The theorems establish necessary conditions and an exact projection loss. The remaining feasibility checks, including simultaneous realization of the other tails at $t=\eta$, use the paper and its [exact checker](../../tools/check_priority_costs.py). The full optimization, perturbations away from the center and the stability estimates are outside this library.

## Verification

The library requires Lean 4.29.0 and mathlib as pinned in the repository. Once the library target is registered, run from the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build PriorityCosts
lake env lean -j1 -t0 -DwarningAsError=true papers/priority-costs/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/priority-costs/Audit.lean
lake env leanchecker -v PriorityCosts.Tail PriorityCosts.Projection PriorityCosts.Orders \
    PriorityCosts.Centers PriorityCosts.Radicals PriorityCosts.Bounds \
    PriorityCosts.Eight PriorityCosts.Nine PriorityCosts
~~~

The audit scans the eight modules and their entry, including generated declarations. It rejects local axioms, unsafe constants and any collected axiom outside the standard set of propositional extensionality, classical choice and quotient soundness.
