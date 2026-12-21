<!-- 195 probability -->
# Layer sizes and Rényi entropy transitions in Boolean meet and join dynamics

AxelHu, with Codex · Preprint 195 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/BooleanLayers.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Take the long-time law on a nonconstant block of $k$ equally biased, distinct coordinates and let $k$ grow. For fixed positive Rényi orders below, at and above one, the entropy has respective orders $k$, $k/(\log\log k)^2$ and $\log k$. The paper describes the transitions between the regimes, the parity effect at negative orders on the positive support, and optimal approximation of the tilted law by conditioning.

## Lean coverage

The fourteen component modules and the root import prove the finite optimization of Proposition 6.4 on positive, nonconstant probability tables and the finite inequalities of Proposition 6.7. The gap is zero directly for constant tables.

All names below lie in BooleanLayers. A Source is a sorted, positive, nonconstant finite probability table. Source.escort constructs the likelihood ratios for any real q greater than one. In Lean, Table.w already includes division by the normalizing constant Z.

* Source.finite_events gives an actual optimal event and an optimal split prefix. It compares the latter with every feasible vector, proves a finite search criterion for every minimizing mass, and characterizes equality and attainment with whole atoms. Source.candidates and Source.formula identify the exact list and the total variation distance. Table.risk_positive identifies the cost as the sum of positive parts over lengths of intervals. No regularity assumption or continuous optimization result is needed.
* The split problem records all accepted masses in the original atoms. The comparison keeps the two parts separate on the common enlarged space. Table.accept_feasible and Table.forget_acceptance treat the distinct comparison obtained by forgetting the acceptance flag.
* Table.best_round quantifies the cost of moving to a neighboring prefix. Source.prefix_bound uses the actual power tilt. With g the gap and ρ the largest tilted atom, Source.quadratic gives g + g² ≤ ρ C(q) and g < ρ C(q). Table.finite_correction gives g ≤ ρ / (4(1+ρ)) even for normalized likelihood ratios having the same ordering and ties as the atom masses.

The sharpness sequences in Proposition 6.7, the passage from Lebesgue subsets to lengths in split atoms, and the layer and entropy asymptotics are proved in the paper.

## Verification

The whole-library audit is separate from the 95 individual axiom checks. Both Python scripts use the standard library. They verify finite profile enclosures, rational tables and event comparisons. Floating-point diagnostics illustrate the limiting formulas.

Finite checks and reference outputs

* [boolean layers](../../tools/check_boolean_layers.py) · [reference output](boolean_layers_expected.txt)
* [boolean rounding](../../tools/check_boolean_rounding.py) · [reference output](boolean_rounding_expected.txt)

From the repository root with the pinned toolchain, run

~~~sh
lake build BooleanLayers
lake env lean -j1 -DwarningAsError=true papers/boolean-layers/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/boolean-layers/Audit.lean
lake env leanchecker -v BooleanLayers
python3 -B tools/check_boolean_layers.py | cmp - papers/boolean-layers/boolean_layers_expected.txt
python3 -B tools/check_boolean_rounding.py | cmp - papers/boolean-layers/boolean_rounding_expected.txt
cd papers/boolean-layers
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
