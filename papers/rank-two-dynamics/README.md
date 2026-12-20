<!-- 191 probability -->
# Stability and transitions in rank-two meet and join dynamics

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/RankTwoDynamics.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Consider the law obtained by drawing two independent samples and keeping their meet or join with equal probabilities. In rank two we identify the distances to the extremizers of the [one-step and tail bounds](../linear-rate/), then relate these distances to the two deficits with sharp constants. The underlying probability law may have both atoms and a diffuse part.

A unique largest internal atom survives with positive limiting mass. A tie of multiplicity $m\ge2$ gives crossing probability asymptotic to $m/((m-1)n^2)$. We derive the first correction and describe the transition as a tie splits at arbitrary relative speeds. For the relative asymptotics near a fixed tie, logarithmically many original iteration steps and a logarithmic number of correction orders suffice to evaluate the time parameter to the required accuracy.

## Verification

The Lean library uses [LinearRate](../../formal/LinearRate.lean) and [ChainDynamics](../../formal/ChainDynamics.lean). It keeps the namespace `LinearRate.RankTwo`. It proves the [nearest extremizer formulas](../../formal/RankTwoDynamics/NearestExtremizers.lean), [stability bounds](../../formal/RankTwoDynamics/Stability.lean) and the normalized limits for a [unique maximum](../../formal/RankTwoDynamics/Winner.lean), a [tie](../../formal/RankTwoDynamics/TieOrbit.lean) and [diffuse internal mass](../../formal/RankTwoDynamics/Diffuse.lean).

The additions to the library prove [nonexpansion and the TV estimates](../../formal/RankTwoDynamics/Nonexpansive.lean), [sharpness at positive times and at the limit](../../formal/RankTwoDynamics/SharpPerturb.lean), the equality cases for the [quadratic tail](../../formal/RankTwoDynamics/TailEquality.lean), [linear tail](../../formal/RankTwoDynamics/LinearEquality.lean) and [mass-dependent one-step](../../formal/RankTwoDynamics/StepEquality.lean) bounds, and [simultaneous attainment](../../formal/RankTwoDynamics/FanSharp.lean) on a measurable lattice at each fixed mass. The [concentration identity](../../formal/RankTwoDynamics/Concentration.lean) yields ratio monotonicity at a multiple maximum, with [equality characterized](../../formal/RankTwoDynamics/ConcentrationEquality.lean).

The exact geometric equivalents for a unique maximum and Sections 4–10 on corrections, joint limits and truncation are manuscript proofs. In Section 10 the first two correction terms have a uniform relative error of order the squared internal mass. Higher-order approximations to the residual product allow arbitrary mass ratios. The joint trajectory estimates near a fixed tie retain their neighborhood hypotheses.

~~~sh
lake build RankTwoDynamics
lake env lean -t0 -DwarningAsError=true papers/rank-two-dynamics/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/rank-two-dynamics/Audit.lean
lake env leanchecker -v RankTwoDynamics
lake env leanchecker --fresh -v RankTwoDynamics
~~~

Independent calculations in Section 11 can be run from this directory. The [finite checks](check.py) and [relative limit checks](check_relative.py) use standard Python. The [higher-order checks](higher.py) also require SymPy. They illustrate and test the formulas.

~~~sh
python3 check.py
python3 check_relative.py
python3 higher.py
~~~

At each fixed internal mass in $(0,1)$ the normalized correction has an explicit upper envelope and a lower envelope with a unique phase transition. The lower comparison is a computer-assisted manuscript proof. The [rational certificates](verify_lower.py) verify its finite polynomial inequalities exactly using SymPy. The [supplementary checks](check_extension.py) test the second-order bracket and the upper comparison with the Python standard library.

~~~sh
python3 verify_lower.py
python3 check_extension.py
~~~

An independent [interval check](bracket.py) encloses the unique transition at $0.353399168452968659757094\ldots$ in a rational interval of width $10^{-57}$. Run it with `python3 bracket.py` using the standard library.
