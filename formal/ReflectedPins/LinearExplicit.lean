import ReflectedPins.LinearTrace

/-! The displayed large-dimension cutoff, with equality admitted at the finite path level. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def linearCut (p : ℕ) := ((p:ℝ)+1)/2+16/(3*(p+1)+32)

variable {p : ℕ} {q s t : ℝ}

theorem linear_test (hp : 2 ≤ p) (hs : linearCut p ≤ s) (ht : linearCut p ≤ t)
    (h : q = min s (min t (p:ℝ))) :
    (p:ℝ)/2 < q ∧ 0 < critical (p+1) s t (3*q/16) := by
  let δ := 16/(3*((p:ℝ)+1)+32)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(3*((p:ℝ)+1)+32)=16 := div_mul_cancel₀ _ (by positivity)
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  change ((p:ℝ)+1)/2+δ ≤ s at hs
  change ((p:ℝ)+1)/2+δ ≤ t at ht
  have hq : ((p:ℝ)+1)/2 < q := by
    rw [h]
    exact lt_min (by linarith only [hs,hd])
      (lt_min (by linarith only [ht,hd]) (by linarith only [hp']))
  refine ⟨by linarith only [hq],?_⟩
  have hh := mul_lt_mul_of_pos_right hq hd
  have hn : 0 < q := by linarith only [hq,hp']
  have hw := mul_le_mul_of_nonneg_left (add_le_add hs ht) hn.le
  unfold critical
  linarith only [he,hs,hh,hw]

theorem Nearby.linear_explicit (hp : 2 ≤ p) (hs : linearCut p ≤ s) (ht : linearCut p ≤ t)
    (h : q = min s (min t (p:ℝ))) : ¬ Nearby p q s t := by
  obtain ⟨hh,hc⟩ := linear_test hp hs ht h
  have hq : q ≤ t := h.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  exact fun P => hc.not_ge (P.linear_threshold (hh.trans_le hq) (by unfold rate;linarith only [hh]))

theorem Path.linear_explicit (hp : 2 ≤ p) (hs : linearCut p ≤ s) (ht : linearCut p ≤ t)
    (h : q = min s (min t (p:ℝ))) :
    ∃ η : ℝ, 0 < η ∧ ∀ q' s' t' : ℝ, q-η ≤ q' → s-η ≤ s' → t-η ≤ t' →
      0 ≤ q' → q' ≤ p → ∀ (n : ℕ) (P : Path n p), η*n < P.error q' s' t' := by
  obtain ⟨hh,hc⟩ := linear_test hp hs ht h
  exact Path.linear_barrier h hh hc

end ReflectedPins
