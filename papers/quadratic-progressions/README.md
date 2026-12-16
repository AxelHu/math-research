<!-- 138 additive -->
# Sidon progressions inside fourth powers of quadratic values

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/QuadraticProgressions.lean) · [Audit](Audit.lean)

For every rational quadratic polynomial with nonzero discriminant,
the fourth powers of its values on an eventually monotone, fixed-sign
integer tail have only a fixed finite union of nonlinear curves and
points supporting nontrivial additive collisions. Every sufficiently
large prime gives Sidon progressions in all but boundedly many residue
classes. A single Sidon subsequence can also retain all but O(√B) of
the first B arguments.

This is a paper proof using truncated Vojta in dimensions at most
three, as stated in the cited OpenAI preprint, and the conic lemma
of [the companion paper](../prime-switching/paper.pdf). The existence question of Erdős and
Graham already follows from the earlier four-term theorem cited
in the paper; the family here is inhomogeneous.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the Wronskian support budget given the vanishing inequality, positive leftover degree in genus zero for $0\le\eta\le1/48$, the finite and infinite contact costs, and the coefficient test for proportional shifted squares. The geometric arguments, Diophantine inputs and resulting asymptotic statements are not formalized. The last residue-class argument is also available as a general conditional [lemma](../../formal/SidonSextics/Progression.lean).

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build QuadraticProgressions
lake env leanchecker --fresh QuadraticProgressions
lake env lean -t0 -DwarningAsError=true papers/quadratic-progressions/Audit.lean
~~~
