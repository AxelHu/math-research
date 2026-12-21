import ReflectedPins.TrimJoint

/-! Allowing losses in all three exponents before taking the finite-path limit. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


/-- The dimension and angular estimates may be obtained at different
slightly smaller exponents, independently of the path errors. -/
def Nearby (p : ℕ) (q s t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ q' s' t', q-ε ≤ q' ∧ s-ε ≤ s' ∧ t-ε ≤ t' ∧ Raw p q' s' t'

namespace Nearby

variable {p r : ℕ} {q s t C : ℝ}

theorem test (P : Nearby p q s t) (ht : (p:ℝ)/2 < t) (hp : 0 < rate p q)
    (hr : (r:ℝ) ≤ p) (hc : C ≤ r) (hn : 0 ≤ C)
    (hs : (p-q)*C < rate p q*(p-r+1)) :
    critical (p+1) s t C ≤ 0 := by
  by_contra! hb
  let L := (p:ℝ)-r+1
  have hL : 0 < L := by unfold L;linarith only [hr]
  let a := (rate p q * L - (p-q)*C)/(2*L+C)
  let b := critical (p+1) s t C / (2+2*C)
  have ha : 0 < a := div_pos (sub_pos.mpr hs) (by positivity)
  have hu : 0 < b := div_pos hb (by positivity)
  let ε := min (t-p/2) (min (rate p q/4) (min (a/2) (b/2)))
  have he : 0 < ε := lt_min (sub_pos.mpr ht)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨q',s',t',hq',hs',ht',P'⟩ := P ε he
  have h₀ : ε ≤ t-p/2 := min_le_left _ _
  have h₁ : ε ≤ rate p q/4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ a/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ε ≤ b/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hp' : 0 < rate p q' := by
    unfold rate at *
    linarith only [hp,hq',h₁]
  have hg : (p-q')*C < rate p q'*((p:ℝ)-r+1) := by
    have hw := (lt_div_iff₀ (by positivity : 0 < 2*L+C)).mp
      (show ε < a by linarith only [h₂,ha])
    have hk := mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ 2*L+C)
    unfold L rate at *
    linarith only [hw,hk]
  have htest := P'.ready.test hp' (by linarith only [ht',h₀]) hr hc hn hg
  have hw := (lt_div_iff₀ (by positivity : 0 < 2+2*C)).mp
    (show ε < b by linarith only [h₃,hu])
  unfold critical at *
  linarith only [htest,hw,hs',mul_le_mul_of_nonneg_left (add_le_add hs' ht') hn]

theorem closed (P : Nearby p q s t) (ht : (p:ℝ)/2 < t) (hp : 0 < rate p q)
    (hq : q ≤ p) (hr : (r:ℝ) ≤ p) (hc : C ≤ r) (hn : 0 ≤ C)
    (hs : (p-q)*C ≤ rate p q*(p-r+1)) :
    critical (p+1) s t C ≤ 0 := by
  have hw := mul_pos hp (by linarith only [hr] : 0 < (p:ℝ)-r+1)
  rcases hn.eq_or_lt with h₀|h₀
  · exact P.test ht hp hr hc hn (by rw [←h₀,mul_zero];exact hw)
  have hsub : Set.Ico (0:ℝ) C ⊆ {z | critical (p+1) s t z ≤ 0} := by
    intro z hz
    apply P.test ht hp hr (hz.2.le.trans hc) hz.1
    rcases hq.eq_or_lt with h'|h'
    · rw [h',sub_self,zero_mul]
      rw [h'] at hw
      exact hw
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hz.2 (sub_pos.mpr h')) hs
  have hcl : IsClosed {z | critical (p+1) s t z ≤ 0} :=
    isClosed_le (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
  have hh := closure_minimal hsub hcl
  rw [closure_Ico h₀.ne] at hh
  exact hh ⟨hn,le_refl _⟩

theorem threshold (P : Nearby p q s t) (ht : (p:ℝ)/2 < t)
    (hq : q ≤ p) (h : 0 < rate p q) :
    critical (p+1) s t (gamma p q) ≤ 0 := by
  obtain ⟨r,hr,he⟩ := attained p q
  have hr' : (r:ℝ) ≤ p := Nat.cast_le.mpr hr
  have hh := mul_pos h (by linarith only [hr'] : 0 < (p:ℝ)-r+1)
  rw [he,reward]
  split
  · rename_i hp
    apply P.closed ht h hq hr' le_rfl (Nat.cast_nonneg _)
    rw [←hp,sub_self,zero_mul]
    rw [←hp] at hh
    exact hh.le
  · rename_i hp
    have hd := sub_pos.mpr (lt_of_le_of_ne hq (Ne.symm hp))
    apply P.closed ht h hq hr' (min_le_left _ _)
      (le_min (Nat.cast_nonneg _) (div_nonneg hh.le hd.le))
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (min_le_right _ _)

theorem excluded (h : (p:ℝ)/2 < min s (min t (p:ℝ)))
    (hs : 0 < critical (p+1) s t (gamma p (min s (min t (p:ℝ))))) :
    ¬ Nearby p (min s (min t (p:ℝ))) s t := by
  intro H
  exact hs.not_ge (H.threshold (lt_min_iff.mp (lt_min_iff.mp h).2).1
    ((min_le_right _ _).trans (min_le_right _ _)) (by unfold rate;linarith only [h]))

end Nearby

end ReflectedPins
