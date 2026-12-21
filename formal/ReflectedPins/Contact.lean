import ReflectedPins.Ramps

/-! An elementary discrete intermediate value bound for the overlap of one moving coordinate and one buffered level. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def contact (P Q : ℕ → ℝ) (L x : ℕ) := ∑ j ∈ range L, P (x+j)*Q j

variable {P Q : ℕ → ℝ} {L : ℕ} {u v e : ℝ}

theorem contact_step (hp : UnitData P) (hq : UnitData Q) (L x : ℕ) :
    |contact P Q L (x+1)-contact P Q L x| ≤ 2+∑ j ∈ range L, |Q (j+1)-Q j| := by
  let f i := P (x+i)*Q i
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 :=
    ⟨mul_nonneg (hp _).1 (hq _).1,(mul_le_of_le_one_right (hp _).1 (hq _).2).trans (hp _).2⟩
  have hh : contact P Q L (x+1)-contact P Q L x =
      f L-f 0 + ∑ j ∈ range L, P (x+1+j)*(Q j-Q (j+1)) := by
    unfold contact
    rw [←sum_range_sub f L,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [show x+(j+1)=x+1+j by omega]
    ring
  rw [hh]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_)
  · exact abs_le.mpr ⟨by linarith only [(hf L).1,(hf 0).2],
      by linarith only [(hf 0).1,(hf L).2]⟩
  · apply sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (hp _).1,abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp _).2

theorem contact_average (P Q : ℕ → ℝ) (L a : ℕ) :
    (∑ i ∈ range L, contact P Q L (a+i)) =
    ∑ j ∈ range L, seg P (a+j) L*Q j := by
  unfold contact seg
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show a+i+j=a+j+i by omega]

theorem discrete_band (f : ℕ → ℝ) (hl : 0 < L) (he : 0 ≤ e)
    (hs : ∀ i, |f (i+1)-f i| ≤ e)
    (hu : u*L ≤ ∑ i ∈ range L, f i) (hv : (∑ i ∈ range L, f i) ≤ v*L) :
    ∃ i < L, u-e ≤ f i ∧ f i ≤ v+e := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have hw : u ≤ v := le_of_mul_le_mul_right (hu.trans hv) hp
  by_contra! h
  by_cases h₀ : f 0 < u-e
  · have hb (i : ℕ) (hi : i < L) : f i < u-e := by
      induction i with
      | zero => exact h₀
      | succ i ih =>
        by_contra! hi'
        linarith only [hw,he,(abs_le.mp (hs i)).2,ih (by omega),h (i+1) hi hi']
    have hh := sum_lt_sum_of_nonempty (s:=range L) (nonempty_range_iff.mpr hl.ne')
      (fun i hi => show f i < u by linarith only [hb i (mem_range.mp hi),he])
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
    exact hh.not_ge hu
  · have hb (i : ℕ) (hi : i < L) : v+e < f i := by
      induction i with
      | zero => exact h 0 hi (le_of_not_gt h₀)
      | succ i ih =>
        exact h (i+1) hi (by linarith only [hw,he,(abs_le.mp (hs i)).1,ih (by omega)])
    have hh := sum_lt_sum_of_nonempty (s:=range L) (nonempty_range_iff.mpr hl.ne')
      (fun i hi => show v < f i by linarith only [hb i (mem_range.mp hi),he])
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
    exact hh.not_ge hv

end Shear

end ReflectedPins
