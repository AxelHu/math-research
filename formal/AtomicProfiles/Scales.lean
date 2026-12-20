import AtomicProfiles.Telescoping

/-! Countable mixing. The input measures include their weights. Index
zero carries the unused mass. No disjointness or least periods are
assumed, and the conclusion controls every positive rank. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Function

variable {α : Type*} [MeasurableSpace α] [MeasurableEq α]
  {T : α → α} {f : α → ℂ} {m : ℕ} {s z : ℕ → ℝ}

theorem all_ranks (ν : ℕ → Measure α) [IsFiniteMeasure (Measure.sum ν)]
    (hT : MeasurePreserving T (Measure.sum ν) (Measure.sum ν))
    (hf : MemLp f 2 (Measure.sum ν))
    (h₀ : ∀ᵐ x ∂ν 0, IsFixedPt T x)
    (hm : 2 ≤ m) (hp : ∀ i : ℕ, ∀ᵐ x ∂ν (i+1), IsPeriodicPt T (m*2^i) x)
    (hd : ∀ i : ℕ, (∫ x, ‖f x - 1‖^2 ∂ν (i+1)) ≤ z i - z (i+1))
    (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, z i ≤ s (m*2^i-1))
    (ha : AntitoneOn s (Set.Ici 1)) {r : ℕ} (hr : 0 < r) :
    bestSq (Measure.sum ν) T f r ≤ s r := by
  obtain ⟨j, k, hk, hrk, hj, hk'⟩ := rank_scale (show 0 < m by omega) hr
  have hi : Integrable (loss T f k) (Measure.sum ν) :=
    sq_integrable (hf.sub (cutoff_mem hT hf k))
  have hc : Integrable (fun x => ‖f x - 1‖^2) (Measure.sum ν) :=
    sq_integrable (hf.sub (memLp_const (1:ℂ)))
  apply (cutoff_bound hT hf hk hrk).trans
  rw [integral_sum_measure hi]
  apply le_trans _ ((hs j).trans (ha hr (hr.trans_le hj) hj))
  apply drop_estimate (fun i => integral_nonneg (fun _ => sq_nonneg _)) hz
  · apply integral_eq_zero_of_ae
    filter_upwards [h₀] with x hx
    exact cutoff_exact (hx.isPeriodicPt k) f
  · intro i hij
    obtain ⟨a,ha'⟩ := hk' i hij
    apply integral_eq_zero_of_ae
    filter_upwards [hp i] with x hx
    rw [ha']
    exact cutoff_exact (hx.mul_const a) f
  · intro i _
    exact (integral_mono (hi.mono_measure (Measure.le_sum ν (i+1)))
      (hc.mono_measure (Measure.le_sum ν (i+1))) (cutoff_loss T f k)).trans (hd i)

end AtomicProfiles
