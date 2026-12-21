import ReflectedPins.Energy

/-! Finite descent to a regular interval, with an explicit lower bound for its length. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

structure Field (p : ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (τ : ℝ) : Prop where
  band : ∀ i < p, UnitData (f i)
  bound : ∀ j, g j ≤ 1
  pos : 0 < τ
  small : τ*p ≤ 1

namespace Field

variable {p a k l : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {ζ τ : ℝ}
variable (F : Field p f g τ)
include F

theorem bonus (a l : ℕ) : score p f g τ a l ≤ mean g a l+τ*p := by
  have hh : (∑ i ∈ range p, (mean (f i) a l)^2) ≤ ∑ _ ∈ range p, (1:ℝ) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hn,hu⟩ := mean_unit (F.band i (mem_range.mp hi)) a l
    linarith only [hu,mul_le_mul_of_nonneg_right hu hn]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh F.pos.le)

theorem max_score (a : ℕ) (hl : 0 < l) : score p f g τ a l ≤ 2 := by
  have hh : mean g a l ≤ 1 := (div_le_one (Nat.cast_pos.mpr hl)).mpr
    (by simpa only [one_mul] using seg_upper a l F.bound)
  linarith only [F.small,F.bonus a l,hh]

theorem descent (hζ : 0 < ζ) (hk : 0 < k) (hl : 0 < l)
    (J : ℕ) (h : 2 < score p f g τ a (k^J*l)+J*(τ*ζ^2/k)) :
    ∃ b w, a ≤ b ∧ l ≤ w ∧ b+k*w ≤ a+k^J*l ∧ flat p f ζ b k w ∧
      score p f g τ a (k^J*l) ≤ score p f g τ b (k*w) := by
  induction J generalizing a with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] at h
    exact False.elim (h.not_ge (F.max_score a hl))
  | succ J ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ] at h
    rw [pow_succ',mul_assoc]
    have hw := Nat.mul_pos (pow_pos hk J) hl
    by_cases hr : flat p f ζ a k (k^J*l)
    · refine ⟨a,k^J*l,le_rfl,?_,le_rfl,hr,le_rfl⟩
      exact Nat.le_mul_of_pos_left _ (pow_pos hk _)
    obtain ⟨j,hj,hs⟩ := increment g hζ F.pos hk hw hr
    have hp : 0 < τ*ζ^2/(k:ℝ) :=
      div_pos (mul_pos F.pos (pow_pos hζ _)) (Nat.cast_pos.mpr hk)
    obtain ⟨b,w,hb,hL,hv,hf,hu⟩ := ih (a:=a+j*(k^J*l)) (by linarith only [hs,h])
    refine ⟨b,w,(Nat.le_add_right _ _).trans hb,hL,hv.trans ?_,hf,?_⟩
    · have he := Nat.mul_le_mul_right (k^J*l) (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at he
      omega
    · exact (lt_of_le_of_lt (le_add_of_nonneg_right hp.le) hs).le.trans hu

end Field

end Shear

end ReflectedPins
