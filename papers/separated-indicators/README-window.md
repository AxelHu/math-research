# A geometric transition for indicator costs

[Paper](geometric-window.pdf) · [TeX](geometric-window.tex) · [Main paper](paper.pdf) · [Interval checks](../../tools/check_geometric_window.py)

Supplement to preprint #214 by AxelHu, with Codex.

For order two and unit weights, let $h_i=w^{2(i-1)}$, $t=1-\gamma/n^2$ and $w=\sqrt{1+t^2}-t$. Write $a=\sqrt2-1$, $v=a^2$, $b=1/v$, $\gamma_*=8(1-\sqrt{1-v})/(1+a)$. In any fixed compact subinterval of $(0,\infty)$ containing $\gamma_*$ in its interior, the fitted suffix model is globally optimal precisely up to a single transition $\gamma_n$ for all sufficiently large $n$. With $r_n=\log_b(n/\gamma_*)$ and $\psi(s)=-s+v^{1-s}/(1-v)$,

$$
\gamma_n=\gamma_*+\frac{2\gamma_*}{n}\big(r_n+\psi(\{r_n\})\big)
          +O((\log n)^2/n^2).
$$

The proof replaces the full matching support test by inequalities for singletons. It determines the first binding label and resolves the two thresholds governing the fitted length and the label to additive error $O((\log n)^2/n)$. Using the actual fitted length or its leading prediction gives different second terms in the count of one-step shifts. Both counts have logarithmic density $\log(b/(b-1))/(2\log b)$, lower ordinary density $1/(2(b-1)^2)$ and upper ordinary density $1/(2(b-1))$.

For $\gamma>\gamma_n$ in the stated window the proof gives strict improvement over the fitted value. The [second supplement](README-capped.md) gives the actual value up to a second transition and bounds the remaining gain beyond it.

## Exact finite checks

~~~sh
python3 -B tools/check_geometric_window.py
cd papers/separated-indicators
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error geometric-window.tex; done
~~~

The Python script uses integer interval arithmetic at resolution $2^{-168}$. At 27 dimensions it establishes a unique transition in a specified interval of width $10^{-16}$. It checks the prefix, all singleton defects, the derivative of the worst defect and the sufficient probability and gap bounds across the interval. This finite computation establishes local uniqueness in each listed interval.

## Lean

[Entry](../../formal/SeparatedIndicators/GeometricWindow.lean) · [Statements](WindowStatement.lean) · [Audit](WindowAudit.lean)

The entry imports only mathlib and the new modules. It is a separate module under the existing library to keep the main paper's original audit independent. With Lean and mathlib v4.29.0 and the library registered, run from the repository root.

~~~sh
export LEAN_NUM_THREADS=1
lake build SeparatedIndicators.GeometricWindow
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/WindowStatement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/separated-indicators/WindowAudit.lean
~~~

| Part | Results under `SeparatedIndicators.Window` |
|---|---|
| Prescribed edge marginals, simultaneous control of all ordered pairs | `path_law` |
| Expected suffix and singleton coefficients | `suffix_mean`, `singleton_mean` |
| Support from the first one or two labels | `load_single`, `load_next`, `load_gap` |
| One law for all labels and all admissible scales | `certificate` |
| Strict limiting margin and nonconstant phase | `cap_bounds`, `cap_margin`, `phase_origin`, `phase_seam`, `phase_middle` |
| Exact regression and difference algebra | `level_formula`, `multiplier_formula`, `shifted_peak`, `profile_step`, `even_sign`, `join_iff` |

The certificate assumes deterministic fitted values, balance, complementary slackness, singleton and margin bounds. It constructs a common finite law from those inputs. The reduction from the measurable problem, the verification of these deterministic assumptions in the window, the limiting analysis, the counting laws and the interval program remain outside this Lean supplement.
