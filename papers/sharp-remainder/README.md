<!-- 215 probability -->
# Sharp second remainders for rank-two meet and join dynamics

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SharpRemainder.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Section 10 of [the rank-two analysis](../rank-two-dynamics/README.md) motivates the logarithmic product. After the first two corrections, the remaining error divided by the first correction and the square of the internal mass is strictly greater than 11/54. Three small equal masses approach that bound.

At a prescribed mass the infimum changes twice. Three equal masses, a tied pair with vanishing third mass, and a single dominant mass in a limiting configuration give the three regimes. Theorem statements in the paper also cover countably many atoms and any diffuse part. The paper proves uniform stability through both transitions and identifies the upper envelope.

## Verification of the main article

The Lean theorem [Law.State.sharp](../../formal/SharpRemainder/Sharp.lean) proves the strict lower bound from a positive largest mass, an arbitrary finite list of nonnegative masses bounded by it, a nonnegative diffuse mass, total mass at most one and positive second elementary coefficient in the remaining law. The product is represented by its infinite sum of logarithms.

- [State](../../formal/SharpRemainder/State.lean) defines the actual inputs. [Evolution](../../formal/SharpRemainder/Evolution.lean) and [OneStep](../../formal/SharpRemainder/OneStep.lean) verify the recurrence and the one-step estimate on those inputs.
- [OrbitMass](../../formal/SharpRemainder/OrbitMass.lean), [Summability](../../formal/SharpRemainder/Summability.lean) and [Sharp](../../formal/SharpRemainder/Sharp.lean) give the decay estimate, convergence and the strict inequality on the orbit.

Sharpness by a limiting configuration, the extension to countably many atoms, the upper bound, the prescribed-mass transitions and all stability statements have manuscript proofs. Five scripts provide exact symbolic or interval checks. The script `check_limits.py` supplies high-precision numerical checks without interval guarantees. The Lean theorem has no dependency on their output.

~~~sh
lake build SharpRemainder
lake env lean -t0 -DwarningAsError=true papers/sharp-remainder/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/sharp-remainder/Audit.lean
lake env leanchecker -v SharpRemainder
lake env leanchecker --fresh -v SharpRemainder
~~~

Run the scripts from this directory with Python 3 and SymPy.

~~~sh
python3 algebra_check.py
python3 check_limits.py
python3 check_partials.py
python3 check_series.py
python3 critical.py
python3 edges.py
~~~

## Local stability at the one- and two-atom boundaries

[Supplement](boundaries.pdf) · [TeX](boundaries.tex) · [Results, proof scope and exact checks](README-boundaries.md) · [Lean statements](BoundaryStatement.lean)

The supplement obtains the exact extremizers at prescribed small distances and the joint ranges of the first two variations. The minimizing coordinate for the second variation at the two-atom boundary has two switches, with a further one precisely above a critical mass between 0.36186 and 0.36189. The combined Lean audit includes the four new modules alongside the original 26.
