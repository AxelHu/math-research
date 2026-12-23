<!-- 223 geometry -->
# Exact overlaps for real analytic contractions on the line

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/AnalyticOverlaps.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

See [Chapter 3](https://hexagonmath.org/pdf/2612.06322v1#page=66) of the [unified monograph](../../monographs/exact-overlaps/README.md) for stationary measures on the interval.

Consider a finite family of real analytic contractions of a compact interval, with nonvanishing derivatives and no common fixed point. For every positive Bernoulli law, the paper gives the dimension of its projection as the smaller of one and the random walk entropy divided by the Lyapunov exponent. The entropy counts equal products only once, combining their probabilities. The argument allows orientation reversals and imposes no separation hypothesis.

Without exact overlaps the attractor has dimension given by the usual pressure root capped at one. The last part of the paper also proves an attractor formula using distinct products in the presence of relations for rational systems with a nonlinear map of degree at least two and for a class with an additional marker. For arbitrary real analytic systems with relations, the statement proved here concerns Bernoulli projections.

## Verification

Lean verifies parts of the argument. The dimension theorems have paper proofs. The statements and audit above expose the following interfaces.

- [HighGenus](../../formal/AnalyticOverlaps/HighGenus.lean) proves eventual high genus from the ramification and orbit data and the numerical Riemann–Hurwitz bound. Identifying the sheets of the algebraic curve is part of the paper.
- [RealObservation](../../formal/AnalyticOverlaps/RealObservation.lean) proves that annular test bounds on a finite real label system give an information bound for one common observation, including the construction of a splitting tree. The analytic estimates supplying the tests remain in the paper.
- [FieldGenerated](../../formal/AnalyticOverlaps/FieldGenerated.lean) proves the dichotomy between projective branches and generation of all polynomial vector fields under the stated holomorphic assumptions. [FieldGenerate](../../formal/AnalyticOverlaps/FieldGenerate.lean) constructs the comparisons realizing a constant vector field from distinct pairs of equal length, a common lower Lipschitz bound and a closeness estimate on one disk in the linearizing coordinate. Its proof derives the zero counts, the separated auxiliary system and the approximation estimates. [FieldAll](../../formal/AnalyticOverlaps/FieldAll.lean) obtains the inverse derivative of every fixed word as a two-sided infinitesimal action and proves that in the nonprojective case their closed Lie span contains every real polynomial field. [FieldGuarded](../../formal/AnalyticOverlaps/FieldGuarded.lean) now imports the interval dichotomy of [FieldWordGap](../../formal/AnalyticOverlaps/FieldWordGap.lean). Starting with analytic complex germs along a nondegenerate real interval, real restrictions preserving the interval, strict derivative bounds, no common fixed point and failure of the exponential lower bound between distinct products, it yields either simultaneous projectivity or a Koenigs coordinate and finite tracking of prescribed polynomial trajectories. The tracking conclusion controls the domains of individual positive and inverse letters on smaller tubes. Passing from real-analytic functions to the input germs, constructing the two transformations on four disks, and the quantitative rigidity argument remain in the paper.
- [GuardObstruction](../../formal/AnalyticOverlaps/GuardObstruction.lean) proves a lower bound on the one-step entropy cost in the absence of a short connected subgraph with more edges than vertices. [GuardChain](../../formal/AnalyticOverlaps/GuardChain.lean) deduces the exponential return bound by conditioning on an event and following the entropy and relative entropy of the actual finite histories. The input at each marked step is the exclusion of a short subgraph for partial injections with witnessed edges.
- [GuardSlots](../../formal/AnalyticOverlaps/GuardSlots.lean) combines the return bound with [SlotLetters](../../formal/AnalyticOverlaps/SlotLetters.lean) to obtain the row entropy inequality directly on one string of independent letters. It includes grouping all spellings of each product and accounts for posterior error even in rare cells. The inputs are the history models, endpoint conditions and elementary numerical thresholds for the rates. [LimitAllLevels](../../formal/AnalyticOverlaps/LimitAllLevels.lean) now constructs the nested connected components of the actual finite sets of maps and proves the entropy-rate bound from the analytic and graph inputs. It proves convergence of the random walk entropy by subadditivity, sums all the refinements for each fixed word length, chooses the constants for the guard method and passes to the limit. Its inputs include the doubly exponential report, the generic single-observation information budget and the local endpoint and graph conditions. These geometric and analytic estimates are proved in the paper.

The one-step costs use natural logarithms. The row inequality converts the resulting bound to base two and uses entropy in bits.

~~~sh
lake build AnalyticOverlaps
lake env lean -t0 -DwarningAsError=true papers/analytic-overlaps/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/analytic-overlaps/Audit.lean
lake env leanchecker -v AnalyticOverlaps
lake env leanchecker --fresh -v AnalyticOverlaps
~~~
