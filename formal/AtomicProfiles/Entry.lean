import AtomicProfiles.Mixture

/-! Weighted mixing at all positive ranks from a one-component bound. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Function

variable {m b : ℕ} {p z s E : ℕ → ℝ}

theorem mixture_all_ranks (ν : ℕ → Measure Torus) [∀ i, IsProbabilityMeasure (ν i)]
    (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hν : ∀ i, MeasurePreserving (times b) (ν i) (ν i))
    (hper : ∀ i : ℕ, ∀ᵐ x ∂ν i, IsPeriodicPt (times b) (m*2^i) x)
    (hE : ∀ i, (∫ x, ‖first x - 1‖^2 ∂ν i) ≤ E i)
    (hp : ∀ i, 0 ≤ p i) (hps : Summable p) (hw : ∑' i, p i ≤ 1)
    (hd : ∀ i, p i * E i ≤ z i - z (i+1))
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, z i ≤ s (m*2^i-1))
    (ha : AntitoneOn s (Set.Ici 1)) {r : ℕ} (hr : 0 < r) :
    bestSq (mixture ν p) (times b) first r ≤ s r := by
  haveI : IsProbabilityMeasure (Measure.sum (components ν p)) :=
    mixture_probability ν hp hps hw
  haveI : IsProbabilityMeasure (mixture ν p) := mixture_probability ν hp hps hw
  have hT := mixture_invariant (p := p) ν hν
  have hf : MemLp first 2 (Measure.sum (components ν p)) :=
    (first_coordinate hb hT).mem
  apply all_ranks (components ν p) hT hf _ hm _ _ hz hs ha hr
  · rw [components]
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    change times b 0 = 0
    exact smul_zero _
  · intro i
    rw [components]
    exact Measure.ae_smul_measure (hper i) _
  · intro i
    rw [components, integral_smul_measure, ENNReal.toReal_ofReal (hp i), smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hE i) (hp i)).trans (hd i)

end AtomicProfiles
