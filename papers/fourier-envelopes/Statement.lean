import FourierEnvelopes

/-!
# Checked endpoints

The dictionary of finitely many ratios and the coercive lower bound
are inputs. Every coefficient in the lifted wave is defined by an
actual Fourier integral on the circle. The shell allocation theorem
allows an additive error for each covariance entry.
-/

open FourierEnvelopes SemigroupLimits MeasureTheory Filter
open scoped Classical Topology ComplexConjugate

noncomputable section

section

variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J] [Nonempty J]
variable {n : ℕ} {S : Set ℤ} {R : Finset ℚ} {δ : ℝ}
variable (d : A) {k : A → ℤ} {v : J → A → ℂ}
variable (hR : Ratios n S R) (h₀ : 0 ∈ S) (hsize : 2 * Fintype.card J ≤ n)
variable (hk : ∀ a, k a ∈ S) (hk' : ∀ a, -k a ∈ S)
variable (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k)
variable (hv : ∀ i, ∑ a, ‖v i a‖^2 ≤ 1)

include hR h₀ hsize hk hk' hn hi hv

example (hδ : 0 ≤ δ) (hm : ∀ i a, ‖v i a‖ ≤ δ) :
    avg (wave k v) = 0 ∧
    (∀ l : ℤ, ‖fourierCoeff (wave k v) l‖ ≤ multiplicity J R * δ^Fintype.card J) ∧
    ∀ t : Point, ∀ B : ℝ, 1 ≤ B → (∀ i, ‖poly k (v i) t‖ ≤ B) →
      ‖wave k v t - wick d k (phased k v t)‖ ≤ errorConstant J R * δ * B^Fintype.card J :=
  circle_transfer d hR h₀ hsize hk hk' hn hi hv hδ hm

omit [Nonempty J] in
example {K M : ℝ} (hK : 0 ≤ K) {j : J} (hj : Weak (v j) K)
    (hM : 0 < M) (hbound : multiplicity J R ≤ M) (L : Finset ℤ) :
    (∑ l : ↥L, ‖fourierCoeff (wave k v) l‖^2) ≤ M ∧
      Weak (fun l : ↥L => fourierCoeff (wave k v) l) (M^2*K) :=
  wave_budget hR h₀ hsize hk hk' hn hi hv hK hj hM hbound L

end

example {I A : Type*} [Fintype I] [Fintype A] {n D : ℕ}
    {R : Finset ℚ} {S : Set ℤ} {k : A → ℤ} {δ : ℝ}
    (P : I → Word A) (c : I → ℂ) (d : A)
    (hR : Ratios n S R) (h₀ : 0 ∈ S) (hk : ∀ a, k a ∈ S)
    (hk' : ∀ a, -k a ∈ S) (hn : ∀ a, k a ≠ 0)
    (hi : Function.Injective k) (hp : Prepared n P δ)
    (hD : ∀ i, (P i).degree ≤ D)
    (hc : ∀ t : Point, ∃ B : ℝ, 1 ≤ B ∧
      (∀ i j, ‖poly k ((P i).weights j) t‖ ≤ B) ∧
      cost P c δ R * B^D < 1 + (mainTerm P c d k t).re) :
    AnalyticWave (sampler P c k) ∧ avg (sampler P c k) = 1 ∧
    (∀ t, ∃ y : ℝ, 0 < y ∧ sampler P c k t = y) ∧
    ∀ l : ℤ, l ≠ 0 → ‖fourierCoeff (sampler P c k) l‖ ≤ peak P c δ R :=
  positive_sampler P c d hR h₀ hk hk' hn hi hp hD hc

example {X A : Type*} {b : X → A → ℂ} {C K : ℝ}
    (hb : Vanishing b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) (x : ℕ → X) (F : ℕ → Finset A)
    (hc : ∀ n, (F n).card ≤ C*M n) (hp : ∀ n, ∀ i ∈ F n, ‖b (x n) i‖^2 * M n ≤ K) :
    Tendsto (fun n => ∑ i ∈ F n, ‖b (x n) i‖^2) atTop (𝓝 0) :=
  hb.block_tendsto hC hK hM x F hc hp

example {I H Ω : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H]
    [MeasurableSpace Ω] {μ : Measure Ω} {Y : I → Ω → ℂ} {c : I → ℂ}
    {W : H → H → ℝ} {A D : I → H → ℝ} {C R L η : ℝ}
    (p : Allocation W A D R) (hC : 0 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hY : ∀ i j, Integrable (fun x => Y i x * conj (Y j x)) μ)
    (hK : ∀ i j, ‖correlation μ Y i j‖ ≤ (if i = j then L else 0) +
      C * overlap (profile W A D) i j + η) :
    ∫ x, ‖(∑ i, c i * Y i x) / (Fintype.card I : ℂ)‖^2 ∂μ ≤
      (L + C*R^4) / Fintype.card I + η :=
  p.grid hC hc hY hK

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ℕ → Ω → ℂ} {m : ℕ → ℝ} {K : ℝ}
    (hint : ∀ n, Integrable (fun x => ‖Z n x‖^2) μ)
    (hE : ∀ n, ∫ x, ‖Z n x‖^2 ∂μ ≤ K / m n)
    (hs : Summable (fun n => (m n)⁻¹)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 0) :=
  grid_ae hint hE hs

#print axioms FourierEnvelopes.circle_transfer
#print axioms FourierEnvelopes.wick_coloured
#print axioms FourierEnvelopes.positive_sampler
#print axioms FourierEnvelopes.wave_budget
#print axioms FourierEnvelopes.Vanishing.block_tendsto
#print axioms FourierEnvelopes.Allocation.grid
#print axioms FourierEnvelopes.grid_ae
#print axioms FourierEnvelopes.Weak.extend_energy
#print axioms FourierEnvelopes.Weak.flat_sum
#print axioms FourierEnvelopes.rectangle_maximum

end
