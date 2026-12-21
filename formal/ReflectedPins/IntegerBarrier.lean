import ReflectedPins.Rounded

/-! The rounded threshold for untrimmed arrays, with no qualitative local sumset hypothesis. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


variable {p : ℕ} {s t q : ℝ}

theorem Nearby.rounded_threshold (P : Nearby p q s t) (ht : (p:ℝ)/2 < t)
    (hq : q ≤ p) (hp : 0 < rate p q) :
    critical (p+1) s t (roundedGamma p q) ≤ 0 := by
  have hq' : 0 < q := by unfold rate at hp;linarith only [hq,hp]
  have hh : (⌈q⌉₊:ℝ)-1 < q := by linarith only [Nat.ceil_lt_add_one hq'.le]
  obtain ⟨r,hr,hc,hn,hs⟩ := rounded_candidate hq hp
  exact P.rounded_closed ht hp hh (sub_nonneg.mpr (Nat.le_ceil q)) le_rfl
    (by linarith only [hh]) hq hr hc hn hs

theorem Nearby.rounded_excluded (h : (p:ℝ)/2 < min s (min t (p:ℝ)))
    (hs : 0 < critical (p+1) s t (roundedGamma p (min s (min t (p:ℝ))))) :
    ¬ Nearby p (min s (min t (p:ℝ))) s t := by
  intro H
  exact hs.not_ge (H.rounded_threshold (lt_min_iff.mp (lt_min_iff.mp h).2).1
    ((min_le_right _ _).trans (min_le_right _ _)) (by unfold rate;linarith only [h]))

theorem Nearby.integer_threshold (P : Nearby p q s t) (ht : (p:ℝ)/2 < t)
    (hq : q ≤ p) (hp : 0 < rate p q) :
    critical (p+1) s t (gamma0 p q) ≤ 0 := by
  have hq' : 0 < q := by unfold rate at hp;linarith only [hq,hp]
  have hh : (⌈q⌉₊:ℝ)-1 < q := by linarith only [Nat.ceil_lt_add_one hq'.le]
  have he : (⌈q⌉₊:ℝ) ≤ p := Nat.cast_le.mpr (Nat.ceil_le.mpr hq)
  apply P.rounded_test ht hp hh (sub_nonneg.mpr (Nat.le_ceil q)) le_rfl
    (by linarith only [hh]) he (by unfold gamma0;linarith only [he])
    (by unfold gamma0;unfold rate at hp;linarith only [hp])
  rw [baseline_eq]
  change (p-q)*(rate p q+bonus q-bonus q) < _
  rw [add_sub_cancel_right,mul_comm]
  exact mul_lt_mul_of_pos_left (by linarith only [hh]) hp

namespace Path

/-- No sequence of finite paths can make all normalized errors small
at once, even after a fixed small reduction in the three exponents. -/
theorem rounded_barrier (hq : q = min s (min t (p:ℝ))) (hh : (p:ℝ)/2 < q)
    (ht : 0 < critical (p+1) s t (roundedGamma p q)) :
    ∃ η : ℝ, 0 < η ∧ ∀ q' s' t' : ℝ, q-η ≤ q' → s-η ≤ s' → t-η ≤ t' →
      0 ≤ q' → q' ≤ p → ∀ (n : ℕ) (P : Path n p), η*n < P.error q' s' t' := by
  by_contra! h
  have hq' : q ≤ p := hq.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht' : q ≤ t := hq.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb : Nearby p q s t := by
    intro ε he
    refine ⟨max 0 (q-ε),s-ε,t-ε,le_max_right _ _,le_refl _,le_refl _,?_⟩
    intro δ hd
    obtain ⟨q',s',t',h₁,h₂,h₃,h₄,h₅,m,T,hT⟩ := h (min ε δ) (lt_min he hd)
    have hu := min_le_left ε δ
    have hv := min_le_right ε δ
    refine ⟨m,T.error q' s' t',hT.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)),?_⟩
    exact ⟨(T.sample s' t' h₄ h₅).weaken (le_max_left _ _)
      (max_le h₄ (by linarith only [hu,h₁])) (by linarith only [hu,h₂])
      (by linarith only [hu,h₃])⟩
  exact ht.not_ge (hb.rounded_threshold (hh.trans_le ht') hq' (by unfold rate;linarith only [hh]))

end Path

end ReflectedPins
