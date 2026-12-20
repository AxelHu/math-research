import AnalyticOverlaps.FieldRepeat

/-!
# Synchronizing small times

The input elementary motions may use unrelated step sequences. For
every sufficiently small positive target time, integer repetition
realizes a prescribed first-order error with exact local inverses.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K L : Set ℂ}
variable {δ ε r M s t : ℝ} {f A B : ℂ → ℂ} {n : ℕ}

lemma Repeated.adjust (h : Repeated Ω φ K f A s M ε (ε / 4) n)
    (hb : Buffer Ω K L f r M (ε / 4)) (he : 0 < ε)
    (hn : n * s ≤ t) (hn' : t ≤ n * s + s) (hs : s * M ≤ ε * t / 2) :
    Side Ω φ K ε t f (A^[n]) := by
  refine ⟨h.analytic, h.trace, ?_⟩
  intro x hx
  have hformula : A^[n] x - x - (t : ℂ) * f x =
      (A^[n] x - x - ((n * s : ℝ) : ℂ) * f x) - ((t - n * s : ℝ) : ℂ) * f x := by
    push_cast
    ring
  rw [hformula]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn)]
  have hx' : ‖f x‖ ≤ M := by linarith [hb.bound x (hb.inner hx)]
  have hsmall := mul_le_mul (show t - n * s ≤ s by linarith) hx' (norm_nonneg _)
    (by linarith : 0 ≤ s)
  exact (add_le_add (h.error x hx) (hsmall.trans hs)).trans (by nlinarith)

lemma Trial.repeat_adjust (h : Trial Ω φ L δ s f A B)
    (hb : Buffer Ω K L f r M (ε / 4)) (he : 0 < ε) (ht : 0 < t)
    (ht' : t * M ≤ min r (ε / 2)) (hs : s * M ≤ ε * t / 2)
    (hd : δ ≤ ε / 4) (hd' : δ ≤ 1) :
    ∃ A' B', Trial Ω φ K ε t f A' B' := by
  let m := ⌊t / s⌋₊
  have hp := h.positive
  have h₁ : m * s ≤ t := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ t / s))
  have h₂ : t ≤ m * s + s := by
    have hu : t / s < m + 1 := Nat.lt_floor_add_one _
    have hv := (div_lt_iff₀ hp).mp hu
    linarith
  have hm := (mul_le_mul_of_nonneg_right h₁ hb.positive.le).trans ht'
  have hd₂ : δ ≤ ε / 2 := by linarith
  exact ⟨A^[m], B^[m], ht,
    (h.up.repeated hp hb he hd₂ hd' hd hm).adjust hb he h₁ h₂ hs,
    (h.down.repeated hp hb.negative he hd₂ hd' hd hm).adjust hb.negative he h₁ h₂ hs,
    h.up.inverse_iterate hp hb he hd₂ hd' hd h.left hm,
    h.down.inverse_iterate hp hb.negative he hd₂ hd' hd h.right hm⟩

/-- All sufficiently small positive times can be prescribed. -/
theorem Available.synchronize (h : Available Ω φ f) (ho : IsOpen Ω)
    (hc : IsCompact K) (hk : K ⊆ Ω) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ t : ℝ, 0 < t → t ≤ u →
      ∃ A B, Trial Ω φ K ε t f A B := by
  obtain ⟨L, r, M, hb⟩ := h.buffer ho hc hk (show 0 < ε / 4 by positivity)
  have hm := hb.positive
  have hr := hb.radius
  refine ⟨min r (ε / 2) / M, by positivity, ?_⟩
  intro t ht ht'
  let δ := min 1 (min (ε / 4) (ε * t / 2 / M))
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨s, A, B, hs, htrial⟩ := h L hb.compact hb.outer δ hp
  exact htrial.repeat_adjust hb he ht ((le_div_iff₀ hm).mp ht')
    ((le_div_iff₀ hm).mp (hs.trans (min_le_of_right_le (min_le_right _ _))))
    (min_le_of_right_le (min_le_left _ _)) (min_le_left _ _)

end AnalyticOverlaps.Field
