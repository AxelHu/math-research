<!-- 286 probability -->
# Vertical prediction from joint eigenfunctions of doubling and tripling

AxelHu, with Codex · Preprint 286 · [PDF](paper.pdf) · [TeX](paper.tex)

For a probability measure on the circle invariant under doubling and tripling, let $E_m$ be the best $L^2$ error in approximating $e^{2\pi i x}$ by a sum of at most $m$ joint eigenfunctions. Write $H(n)$ for the Shannon entropy of the first $n$ binary digits in nats. No ergodicity hypothesis is needed.

* If $E_m=O(m^{-a})$ with $a>1/3$, the law is purely atomic and its discrete entropy is finite.
* If $E_m=O(m^{-1/3})$, then $H(n)=O((\log(2n))^{8/3})$. For the additional factor $(\log(2m))^{-s}$ in the error, $s>5/6$ suffices for atomicity and $s>4/3$ suffices for finite entropy.
* For $0<a<1/3$ the bound is $H(n)=O(n^{1-3a}(\log(2n))^{1+2a})$.

These are sufficient conditions. Optimality of the thresholds is open. See [Preprint 276](../spectral-sampling/paper.pdf) for the one-multiplier problem. When doubling is ergodic the doubling and joint errors coincide.

## How the prediction works

Given $n$ future bits, the error probability in predicting the preceding bit is at most a constant times the average of $E_0^2,\ldots,E_{m-1}^2$ for $m$ of order $n^{3/2}/\log(2n)$, with a sufficiently small constant. A horizontal polynomial with a gap uses only the known suffix. The vertical terms it leaves unresolved are sums of polynomial exponentials, with frequencies and degree bounds fixed independently of the point. Two competing prefixes would make a low-rank Hankel matrix fit the moduli of a dyadic phase sequence. Proposition 5 rules this out quantitatively. Summable prediction errors imply atomicity by recovering successively longer words from a fixed terminal block.

## Lean scope

The [library](../../formal/VerticalPrediction.lean) uses real representatives and half-open binary cells. The [statement file](Statement.lean) displays the main hypotheses. Inside the `VerticalPrediction` namespace the following results are formally proved.

* `correlation_bound` and `denominator_bound` prove Lemma 4 and Proposition 5. This includes diagonalizing the Gram matrix, the row and column estimates, exact phase cancellation for powers of two, the two vanishing moments, and $q\le3200R^2$ from the stated error in the moduli.
* `rank_packet` and `fits_unique` handle repeated frequencies and variable degrees. Given a budget and two accepted prefixes, the latter proves that the indicated binary residues agree.
* `mistake_tail`, `decoder_atomic` and `summable_risk_atomic` give the one-bit decoder criterion and its application to finite template risks. The risk integrates a separate infimum over fitting coefficients at each word. The proof works for every finite invariant Borel measure and does not require the infima to be attained.
* `light_budget` and `heavy_budget` sum the layer costs under the explicit incidence bounds in Section 4. `Waves.energy_sum` uses genuine invariant measures and joint eigenfunctions. `Forecast.transfer` converts multiplier and residual estimates into the integrated risk bound. `certified_atomic` and `one_third_atomic` then prove atomicity from a summable averaged squared-error profile and from a power law, respectively, **given the certificates below**.

A `Certificate` records $m$ distinct joint frequencies with square-integrable components whose masses are the successive differences of the squared-error profile $e_i$. Zero components at fresh frequencies can fill unused slots. It includes the finite forecast and the two analytic transfer bounds. The integrated squared residual is bounded by $B(e_m+1/m)$ and the squared multiplier approximation errors by $B(i+1)/m$ for zero-based indices $i$. For `one_third_atomic` these data are assumed at the sizes $\lceil n^t\rceil$ for each $1<t<3/2$ and all sufficiently large $n$. The power-law hypothesis uses $e_i\le C/(i+1)^{2a}$.

The construction of those certificates from the true projection errors is proved on paper. This includes the analytic polynomial in Lemma 7, the localization and Taylor estimates, the two-variable isometry bound and the finite-grid comparison. The general Shannon entropy arguments, logarithmic summability comparison and finite discrete entropy conclusion are also paper proofs.

## Verification

From the repository root, with its pinned Lean toolchain and registered library, run

```sh
lake build VerticalPrediction
lake env lean -j1 -t0 -DwarningAsError=true papers/vertical-prediction/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/vertical-prediction/Audit.lean
set -- VerticalPrediction
for file in formal/VerticalPrediction/*.lean
do
  set -- "$@" "VerticalPrediction.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
python3 -B -O tools/check_vertical_prediction.py
```

The [audit](Audit.lean) checks all 20 modules and allows only propositional extensionality, classical choice and quotient soundness. The [Python script](../../tools/check_vertical_prediction.py) uses only the standard library. It checks exact cancellation on dyadic shells, a polynomial exponential Hankel factorization, rational examples of the gap filter, the weighted residual identity and digit stationarity. No numerical test enters the proof.
