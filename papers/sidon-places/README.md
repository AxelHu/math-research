<!-- 130 additive -->
# Rational and integral Sidon sequences at all places

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean library](../../formal/SidonPlaces.lean) · [Audit](Audit.lean)

This answers Problems 3 and 5 of
[Cilleruelo and Ruzsa (2004), p. 507](https://acta.hu/download.phtml?id=2797#page=3)
in a common construction. There is one increasing sequence of positive
odd integers $a_j\le 2^{O(\sqrt j)}$ such that the unordered two-term sums
of the first $n$ terms are separated by $\gg_p (n\log n)^{-2}$ in
every $p$-adic metric. Divide each integer by the highest power of two
not exceeding it: the resulting dyadic rationals have the same separation
bound modulo one.

Simultaneous rounding uses compatible logarithms of primes. A two-factor sieve gives
a cap for collisions with exactly one coarsely rounded entry. A second,
three-factor sieve, using character sums or modular hyperbolas, saves the
extra logarithm needed for the square root in the growth bound. No claim about removing logarithms (Problems 2 and 4) or the
ordinary density exponent of infinite Sidon sequences is made.

## Verification

**Selected results, not an end-to-end proof.** Given the per-shell deletion bounds, the Lean library proves the deterministic common deletion step of Section 7: at least $n$ labels survive through $2n$, deletion of largest uncancelled labels works simultaneously for all tests, and sorting within square-root bands gives the bounds $8n$ and $16n$. The construction of the inputs by sieving, exponential sums and probability, and the final asymptotic claims, are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SidonPlaces
lake env leanchecker --fresh SidonPlaces
lake env lean -t0 -DwarningAsError=true papers/sidon-places/Audit.lean
~~~
