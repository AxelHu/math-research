import AnalyticOverlaps.FieldSample

/-!
# Changing sign and scale for finite traces
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K : Set ℂ}
variable {ε η t c : ℝ} {f A B : ℂ → ℂ}

lemma Side.scale (h : Side Ω φ K η t f A) (ht : 0 < t)
    (hc : 0 < c) (he : η ≤ ε) (hη : η ≤ ε / c) :
    Side Ω φ K ε (t / c) (c • f) A := by
  refine ⟨h.analytic, h.trace.mono Subset.rfl he, ?_⟩
  intro z hz
  have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Pi.smul_apply, Complex.real_smul, Complex.ofReal_div,
    ← mul_assoc, div_mul_cancel₀ _ hne]
  exact ((h.estimate z hz).trans (mul_le_mul_of_nonneg_right hη ht.le)).trans
    (le_of_eq (by ring))

lemma Trial.scale (h : Trial Ω φ K η t f A B)
    (hc : 0 < c) (he : η ≤ ε) (hη : η ≤ ε / c) :
    Trial Ω φ K ε (t / c) (c • f) A B :=
  ⟨div_pos h.positive hc, h.up.scale h.positive hc he hη,
    by
      rw [show -(c • f) = c • (-f) by funext z; simp [Pi.smul_apply, Complex.real_smul]]
      exact h.down.scale h.positive hc he hη, h.left, h.right⟩

lemma available_zero (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Available Ω φ 0 := by
  intro K _ hk ε he
  have h : Side Ω φ K ε ε 0 id := by
    refine ⟨analyticOnNhd_id, Trace.empty hk he.le, ?_⟩
    intro z _
    simp only [id_eq, sub_self, Pi.zero_apply, mul_zero, norm_zero]
    exact mul_nonneg he.le he.le
  exact ⟨ε, id, id, le_rfl, he, h, by rw [neg_zero]; exact h,
    fun _ _ => rfl, fun _ _ => rfl⟩

lemma Available.negative (h : Available Ω φ f) : Available Ω φ (-f) := by
  intro K hc hk ε he
  obtain ⟨t, A, B, ht, ht'⟩ := h K hc hk ε he
  exact ⟨t, B, A, ht, ht'.negative⟩

lemma Available.scale_pos (h : Available Ω φ f) (hc : 0 < c) : Available Ω φ (c • f) := by
  intro K hK hk ε he
  let η := min ε (min (ε * c) (ε / c))
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨t, A, B, ht, ht'⟩ := h K hK hk η hp
  refine ⟨t / c, A, B, (div_le_iff₀ hc).mpr (ht.trans (min_le_of_right_le (min_le_left _ _))),
    ht'.scale hc (min_le_left _ _) (min_le_of_right_le (min_le_right _ _))⟩

lemma Available.scale (h : Available Ω φ f) (c : ℝ) : Available Ω φ (c • f) := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rw [show c • f = (-c) • (-f) by funext z; simp [Pi.smul_apply, Complex.real_smul]]
    exact h.negative.scale_pos (neg_pos.mpr hc)
  · rw [hc, show (0 : ℝ) • f = (0 : ℂ → ℂ) by funext z; simp [Pi.smul_apply, Complex.real_smul]]
    exact available_zero _ _
  · exact h.scale_pos hc

end AnalyticOverlaps.Field
