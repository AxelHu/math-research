<!-- 276 probability -->
# Sharp block entropy bounds from eigenfunction approximation

AxelHu, with Codex · Preprint 276 · [PDF](paper.pdf) · [TeX](paper.tex)

Let μ be a probability invariant under doubling on the circle. Write $E_m$ for the best $L^2$ error of a sum of at most $m$ doubling eigenfunctions in approximating $e^{2\pi i x}$. With $\varphi(u)=u\log(e/u)$ and $\varphi(0)=0$, the first $n$ binary digits have entropy

$$H(n)\ll 1+\sum_{m=1}^n \varphi(E_m^2).$$

Sampling the prediction errors at the same random times estimates many spectral components together. For $E_m=O(m^{-a})$ the resulting orders are attained throughout $0<a\le1/2$. At $a=1/2$ an ergodic example has entropy of order $\log^2 n$. A separate argument yields pure atomicity when $\sum_m E_m^2$ converges.

Proposition 7 gives the optimal constant $\kappa=0.73087065\ldots$ in a first-to-second chord moment estimate. The resulting sufficient conditions for an ergodic law to have a single periodic orbit are not known to be optimal. The tripling refinement of the entropy bound uses [Preprint 224](../return-entropy/paper.pdf).

## Lean scope

The [library](../../formal/SpectralSampling.lean) uses real representatives, with `twice x = Int.fract (2*x)` and `unitPhase x = exp(2πix)`. The [statement file](Statement.lean) exposes the hypotheses.

* **Atomicity and periods.** `bestSquared μ m` is the infimum of the actual **squared** errors. A `RawList` specifies measurable square-integrable eigenfunctions with arbitrary phases in turns. Only its first $m$ entries are used. Zero entries and repeated phases are allowed. `RawList.packet` combines repeated phases and fills unused slots. `best_squared_atomic` proves concentration on the rationals for every finite measure preserved by doubling with summable best squared errors. `best_squared_mass` proves the quantitative bound of Proposition 10 with $K=1$. No simultaneous optimizer, conditional identities or ergodicity assumptions are supplied to these theorems.
* **Ergodic criteria.** `dyadic_one_orbit` and `integer_one_orbit` prove the one-multiplier criteria with $K=1$, using eventual dyadic bounds below $1/18$ and an eventual uniform margin below $1/16$, respectively. The conclusions give one finite orbit carrying the probability. The sharper coefficients using $\kappa$ remain on paper.
* **Two proof routes.** `Waves.packet_obstruction` and `Waves.packet_return` use conditional expectation over invariant Borel events. `dictionary_atomic` permits separate dictionaries at every scale. Independently, `Waves.summable_errors_atomic` starts from a single ordered sequence with distinct eigenvalues and constructs a conditional profile by restricting finite-section identities to invariant events.
* **Sampling and accumulation.** `shared_sampling` proves the risk and output entropy estimates for finite experiments, using $512m$ samples. `sampling_to_blocks` proves the numerical block bound from explicit hypotheses on first moments, squared biases, record updates, information costs and terminal decoding. The analytic passage from an arbitrary invariant law to such estimates, the general Shannon entropy argument, the joint and invariant-dependent phase extensions, the optimal chord ratio, finite discrete entropy and the infinite examples are paper proofs.

[Addendum on joint spectral measures](README-joint-spectrum.md) · [Finite checks](../../tools/check_joint_spectrum.py)

## Verification

Run from the repository root with its pinned Lean toolchain and registered library.

```sh
lake build SpectralSampling
lake env lean -j1 -t0 -DwarningAsError=true papers/spectral-sampling/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/spectral-sampling/Audit.lean
set -- SpectralSampling
for file in formal/SpectralSampling/*.lean
do
  set -- "$@" "SpectralSampling.$(basename "$file" .lean)"
done
lake env leanchecker -v "$@"
python3 -B -O tools/check_spectral_sampling.py
```

The [audit](Audit.lean) checks all 32 library modules. Its axiom allowance consists of propositional extensionality, classical choice and quotient soundness. The [Python check](../../tools/check_spectral_sampling.py) uses the standard library and exact rational arithmetic. It verifies finite instances of the sampling identities, dyadic selection and marker decoding. It encloses $\kappa$ using Machin's formula, alternating Taylor bounds and geometric tail bounds.
