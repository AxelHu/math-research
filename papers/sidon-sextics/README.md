<!-- 129 additive -->
# Sidon polynomials of degree six

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SidonSextics.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Assume the rational-point case of the truncated Vojta inequality, as
specified in the paper. For a nonempty Zariski open set of rational
parameters, the sextic

$$f(X)=X^6+c_3 X^3+c_2 X^2+c_1 X$$

has the following properties on a sufficiently large positive integer
tail:

- The nontrivial collisions of two-term sums lie in a finite union of
  points and curves of degree at least two.
- For each sufficiently large prime, all but a bounded number of the
  residue classes, taken **one at a time**, give Sidon sequences.
- One can instead remove a set of arguments with counting function
  $O_f(\sqrt{B})$ up to $B$.

Choosing integral parameters and substituting a suitable arithmetic
progression gives a strictly increasing integer sextic sequence on all
nonnegative indices. Even sums with two equal terms are allowed.

This is a lower-degree result related to [Erdős problem 324](https://www.erdosproblems.com/324).
A [four-term equation theorem](https://math.mit.edu/~drew/alpoge-anon-claude/project-12/logs/FourTermEquation.lean)
already gives a degree-seven example by a progression. The paper does
not assert that the sixth powers themselves are Sidon or certify a
particular numerical sextic.

## Verification

**Selected results, not an end-to-end proof.** The geometric production of
a polynomial vanishing on the collisions but not on the full diagonal
is a manuscript argument. The Vojta inequality, the exclusion of
exceptional surfaces and the bound for deletions are not formalized.

The [three interfaces](Statement.lean) spell out their assumptions with
standard Lean and Mathlib types:

1. `real_jacobian` gives a sixth-power version of the derivative
   separation estimate in Lemma 5.1, with explicit constants.
2. `residue_classes` proves the uniform bound on exceptional classes
   **given** the polynomial witness.
3. `degree_six_reduction` proves the existence of a strictly increasing
   degree-six Sidon polynomial **given** the witness for one integral
   parameter choice. The degree and injectivity assertions are included.

Other checks include the [two-point trace calculation](../../formal/SidonSextics/Trace.lean),
[local polynomial identities](../../formal/SidonSextics/Moments.lean)
and the [modulo 17 certificate](../../formal/SidonSextics/Witness.lean)
used to exclude lines.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build SidonSextics
lake env lean -t0 -DwarningAsError=true papers/sidon-sextics/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-sextics/Audit.lean
lake env leanchecker -v SidonSextics
~~~

The [audit](Audit.lean) checks all ten local modules (including the entry
point), traverses dependencies and rejects extra axioms. For a fresh
kernel replay including dependencies, use
`lake env leanchecker --fresh -v SidonSextics`.
