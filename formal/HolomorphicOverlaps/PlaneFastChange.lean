import HolomorphicOverlaps.PlaneRechart

/-!
# Superexponential distances through a holomorphic change of variable
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω K : Set ℂ} {H : ℂ → ℂ} {φ : ι → ℂ → ℂ}
  {C : ℝ} {p q : ℕ → List ι} {u : ℕ → ℝ}

lemma ConformalMap.fast (h : ConformalMap Ω H) (hm : ∀ i, MapsTo (φ i) Ω Ω)
    (hk : IsCompact K) (hs : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (hf : FastOn φ p q K C u) :
    ∃ B, FastOn (fun i => rechart Ω H (φ i)) p q (H '' K) B u := by
  obtain ⟨L, hL, hu⟩ := compact_upper hk (h.analytic.mono hs)
  refine ⟨L * C, hf.length, mul_pos hL hf.constant, ?_, ?_, hf.logarithm⟩
  · filter_upwards [hf.distinct] with j hj he
    apply hj
    intro z hz
    have he' := he (mem_image_of_mem H hz)
    rw [h.word_rechart hm _ (hs hz), h.word_rechart hm _ (hs hz)] at he'
    exact h.injective (hs (word_maps hv _ hz)) (hs (word_maps hv _ hz)) he'
  · filter_upwards [hf.bound] with j hj
    rintro _ ⟨z, hz, rfl⟩
    rw [h.word_rechart hm _ (hs hz), h.word_rechart hm _ (hs hz), mul_assoc]
    exact (hu _ (word_maps hv _ hz) _ (word_maps hv _ hz)).trans
      (mul_le_mul_of_nonneg_left (hj z hz) hL.le)

/-- For Lean's real logarithm, the convergence itself excludes zero
gaps eventually. This lets the external theorem avoid imposing a second
noncoincidence hypothesis on the observation set. -/
lemma fast_positive_gap (hb : Bornology.IsBounded K) (hn : K.Nonempty)
    (hv : ∀ i, MapsTo (φ i) K K) (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop) :
    FastOn φ p q K 1 (fun j => wordGap φ K (p j) (q j)) := by
  refine fast_of_gap hb hv heq ?_ hlog
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with j hj he
  have hset : (fun z => ‖word φ (q j) z - word φ (p j) z‖) '' K = {0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [he hy]
    · rintro (rfl : x = 0)
      obtain ⟨z, hz⟩ := hn
      exact ⟨z, hz, by simp [he hz]⟩
  simp [wordGap, hset] at hj

end HolomorphicOverlaps
