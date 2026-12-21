<!-- 296 geometry -->
# A sharp bias transition on a common support at the critical dimension

AxelHu, with Codex · Preprint 296 · [PDF](paper.pdf) · [TeX](paper.tex)

Fix a nonlinear conformal first law of dimension $0<s<D$ as in Section 2 and write $t=D-s$. A single compact second support carries independent binary laws, all of uniform local dimension $t$. At level $i$ each available digit has probability $1/2+c u_i/\sqrt t$ of being one for all sufficiently large $i$. The deterministic $u_i$ decrease to zero.

* For $|c|<\sqrt{(\ln 2)/2}$ every admissible observation of the independent pair has absolutely continuous output. Its localized pieces satisfy a prescribed subexponentially weighted frequency bound.
* For $|c|\ge\sqrt{(\ln 2)/2}$ every observation locally Lipschitz near almost every input has singular output. Admissible observations still have exact dimension $D$.
* The same support works for all analytic probabilities $q(u_i)$ with $q(0)=1/2$. Use the sign of the first nonzero coefficient in $(t+u^2)H_2(q(u))-t$, where $H_2$ is the entropy in bits. For a test vanishing identically the construction allows either outcome by choosing the support in advance.

Theorem 4.2 classifies the singularity sets for a fixed continuous admissible observation. On any finite parameter cube one can prescribe any relative $G_\delta$ set. The construction works simultaneously for all admissible observations. All biases have the same Taylor series at zero and are polynomial in the parameters at each level. Integrating any Hölder test of the partner gives an entire function of the parameters, even though distinct parameter values give mutually singular laws.

Theorem 4.4 prescribes the whole singular mass function $b(x)$ by mixing over one extra coordinate. This is possible exactly when $\{b\ge c\}$ is a relative $G_\delta$ for each $0<c\le1$. One common null set carries every singular component for a fixed observation. A Borel map recovers the parameter from one sample of the partner, and integration of Hölder tests still extends holomorphically. The free bits are independent conditional on the extra coordinate.

At $s=D$ an independent nonatomic partner of upper box dimension zero can still give absolute continuity. Theorem 5.1 characterizes the singular alternative for all admissible observations. Section 6 verifies an explicit strongly separated nonlinear example.

The source estimate in Proposition 2.1 and the dimension assertion for admissible images use [Smooth images and dissonance for nonlinear conformal measures](../smooth-dissonance/paper.pdf) (Preprint 294). The proof of singularity for locally Lipschitz observations uses a cover of the input product.

## Lean scope

The [library](../../formal/CriticalPartners.lean) imports Mathlib. The [statement file](Statement.lean) checks the main interfaces without invoking any other paper's Lean modules.

* `budget_diagonal` chooses simultaneous stages for fixed-precision inputs. `SourceBudget` specifies the positive sublinear cost, its decreasing ratio and the eventual logarithmic lower bound.
* `entropy_sandwich` derives two-sided entropy loss by two mean value theorems. `endpoint_loss` and `subcritical_gain` establish the exact coefficient and a negative fourth-order bound at equality. `linear_sign` fixes the sign for every real $c$.
* `analytic_side` and `eventual_signed_rate` use analytic factorization and handle an identically zero test. `window_error` controls rounding and all forced zero blocks for every interval. `analytic_window` includes the finite initial range, the entropy variation and the signed excess.
* `array_mean`, `log_mass_ratio` and `one_sided` compute conditional information for actual finite products and prove the exponential deviation bound. `all_windows` and `linear_windows` give the retained-cell or sparse-cover estimate at all sufficiently large levels for every prescribed positive relative length. The constants can depend on that fraction.
* `retained_energy` proves the critical cancellation after arbitrary restriction to submasses, for any cluster of fine cells with a given cardinality bound. `weighted_bands` proves weighted summability from the four scalar band errors, with the polynomial factor enlarged from $n^{3/2}$ to $n^2$.
* `singular_germs` proves mutual singularity of measures with the specified common prefix readings and mass bounds. `singular_image` proves singularity of a measurable pushforward given those prefix bounds and the per-prefix volume estimate. `prefix_volume` derives its cost from a finite cover. `endpoint_bits` gives the positive window conclusion at $t=0$ and an infinite subsequence satisfying arbitrary prescribed tolerances while leaving infinitely many active bits unused. `cutoff_tail` and `mixture_prefix` check the cutoff distribution and the resulting prefix lower bound.
* `Parameters.singular_parameters` and `Parameters.singular_mass_superlevel` prove the two necessary topological conditions for weakly continuous probability laws. The latter uses the mass of the singular part in the Lebesgue decomposition. `Parameters.algebra_tests` constructs the infinitely recurring and eventually small tests for an arbitrary relative $G_\delta$ using any separating real algebra of continuous functions on a compact metric space.

The Lean index starts at zero. Level $i+1$ is index $i$ and a window uses $j\le i<n$. For a general source budget the canonical implementation caps its ratio at one and clips the first real rates to $[0,D]$ and probabilities to $[1/4,3/4]$. These operations are eventually inactive. The paper instead uses a small initial cap for the rates. These choices can yield different individual sets because the cumulative floor retains a bounded offset. The arbitrary-schedule lemmas apply before the canonical specialization.

The source moment and good-set estimates, the geometric and Fourier estimates of Preprint 294, Euclidean coding and local dimension, construction of the infinite laws, the smooth bias realizing the parameter tests, holomorphic test integrals, decoding and the common null carrier, the final absolute continuity argument, the submersion criterion and the planar example are proved on paper. The measure-theoretic Lean consequences have the explicit prefix and volume hypotheses listed above. No full formalization of Theorem 1.1 or 5.1 is claimed.

## Verification

From the repository root with the pinned Lean toolchain, run

```sh
lake build CriticalPartners
lake env lean -j1 -t0 -DwarningAsError=true papers/critical-partners/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/critical-partners/Audit.lean
lake env leanchecker -v CriticalPartners
lake env leanchecker -v --fresh CriticalPartners
python3 -B -O papers/critical-partners/checks/verify.py
```

[Audit.lean](Audit.lean) checks declarations across all 31 modules and permits only the three standard Lean axioms. The [independent checks](checks/verify.py) use rational enclosures for logarithms and entropy. They evaluate two constant-rate portions of a finite schedule through length $2^{448}$ by summing endpoints. The checks cover both signs, the exact threshold, opposite order-12 perturbations of the identically zero test, the zero-dimensional schedules and the parameter bracket in Section 6. They are illustrations and do not enter the proof.
