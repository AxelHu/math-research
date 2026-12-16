<!-- 131 additive -->
# Rotation covers of Dickson collision surfaces

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/DicksonSurfaces.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For odd $d\ge5$, let $D_d(t+t^{-1})=t^d+t^{-d}$.
Consider an irreducible surface in

$$D_d(x_1)+D_d(x_2)=D_d(x_3)+D_d(x_4).$$

Assume every coordinate pair is algebraically independent. Lift the
surface by $x_i=t_i+t_i^{-1}$. If the rotations preserving a lift
project onto the full rotation group at each coordinate, the
surface is of log general type. The rotations need not be independent.
This geometric theorem does not assume an arithmetic conjecture.

For $f(X)=X^5-5X^3+5X$, assume the rational-point case of the
truncated Vojta inequality as specified in the paper. Any component
of the closure of nontrivial positive integral collisions on the
tail $x_i\ge3$ containing the entire diagonal must be a surface
on which some $x_i$ is rational in the four values of $f$.
Only such components can obstruct the indicated congruence sieve.

This **does not** prove the existence of a degree-five Sidon
polynomial. See [the sextic construction](../sidon-sextics) for a
different result related to [Erdős problem 324](https://www.erdosproblems.com/324).

## Verification

**Selected checks, not an end-to-end formalization.** The
[three statements](Statement.lean) use standard types. They verify:

- the scalar intersection bound for an arbitrary finite collection
  of ramification orbits, given the geometric inequalities;
- the bound on the number of collapsed $(-2)$-curves, given the
  numerical inequalities on arbitrarily large covers;
- uniqueness of a real inverse of the quintic above the value 2.

Other checks include the [orbit weight tables](../../formal/DicksonSurfaces/Bounds.lean)
and the [opposite-pair calculation](../../formal/DicksonSurfaces/Roots.lean).
The log models, Kummer covers, geometric intersection estimates,
log bigness and the arithmetic use of Vojta are manuscript arguments.

From the repository root after [setup](../../tools/README.md):

~~~sh
set -e
lake build DicksonSurfaces
lake env lean -t0 -DwarningAsError=true papers/dickson-surfaces/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/dickson-surfaces/Audit.lean
lake env leanchecker -v DicksonSurfaces
~~~

The [audit](Audit.lean) scans all six local modules including
the entry point, traverses dependencies and rejects extra axioms.
For a fresh replay including dependencies use
`lake env leanchecker --fresh -v DicksonSurfaces`.
