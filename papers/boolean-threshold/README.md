<!-- 201 probability -->
# Simultaneous time and block limits for Boolean meet and join dynamics

AxelHu, with Codex · Preprint 201 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/BooleanThreshold.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For independent fair bits the probability of a nonconstant block of size $k$ after $n$ steps is asymptotic to $\min\{6(\log\log k)^2/(\pi^2 n),1\}$ along every joint limit $n,k\to\infty$. With unequal marginal biases the two endpoint probabilities saturate separately. The comparison theorem allows dependence and does not require exchangeability. The entropy conclusion does use exchangeability.

## Lean coverage

The library contains fourteen component modules and a root import. Section 8 identifies the finite inputs and proves a direct upper estimate.

* BinaryLaw and Dynamics implement finite weighted laws, gates, the orbit, preservation of marginals, one-step hitting losses and monotonicity.
* Polarization, Pairs, Reflection and Fair prove the comparison for subprobabilities, the actual pair recurrence, submodular bounds, complementation and the fair bound given the finite reference identities.
* ClockStep, LogClock and Universal prove the sharp common clock under the reference and deterministic profile hypotheses. PairPhase proves the exact logarithmic correction for positive pair excesses, with an explicit error at each time.
* Barriers and SoftInput prove the uniform relative bounds of Theorem 1.1 under the three specified analytic inputs. The upper estimate uses the common clock directly. Profile.joint takes Profile h, h 2 = 1, BalanceInput h and ShapeInput h α. The last two are explicit existence and inequality hypotheses on finite laws derived in the paper from integrals. Lean does not construct the integral law or establish concentration and the analytic inequalities. The theorem quantifies the common time before the dimension and the input law.
* Threshold and Transfer prove the threshold inequalities and relative transfer for finite weighted samples. They admit strict or weak endpoints chosen independently at every time. The hypotheses on the three sampled moments and on the pair moment are explicit. The sampling identities, asymptotic input on sample sizes, infinite mixing measures and entropy section are proved on paper.

The formal moment with index $j$ corresponds to $L_{j+1}$ in the article. The upper threshold comparison uses the rational factor $1+1/(kb)$ and gives the same limit as the exponential bound in the text. The higher-order acceleration used for the numerical phase intervals is proved in Section 8.

## Verification

The whole-library audit accompanies 107 individual axiom checks. The first script checks finite subset comparisons, updates and pair dynamics. Its floating-point comparisons are illustrative. The second uses rational enclosures for four pair phases. Both use only the Python standard library.

Finite checks and reference outputs

* [boolean threshold](../../tools/check_boolean_threshold.py) · [reference output](boolean_threshold_expected.txt)
* [boolean pair phase](../../tools/check_boolean_pair_phase.py) · [reference output](boolean_pair_phase_expected.txt)

From the repository root with the pinned toolchain, run

~~~sh
lake build BooleanThreshold
lake env lean -j1 -DwarningAsError=true papers/boolean-threshold/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/boolean-threshold/Audit.lean
lake env leanchecker -v BooleanThreshold
python3 -B tools/check_boolean_threshold.py | cmp - papers/boolean-threshold/boolean_threshold_expected.txt
python3 -B tools/check_boolean_pair_phase.py | cmp - papers/boolean-threshold/boolean_pair_phase_expected.txt
cd papers/boolean-threshold
for pass in 1 2 3; do pdflatex -halt-on-error paper.tex; done
~~~
