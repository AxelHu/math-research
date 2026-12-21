import ReflectedPins.Contact

/-! Parameter bookkeeping for a wide angular prefix. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

structure Wide (E δ : ℝ) (L : ℕ) : Prop where
  pos : 0 < δ
  tiny : δ ≤ 1
  unit : 1 ≤ E
  room : 8*E ≤ δ^4*L

namespace Wide

variable {E δ : ℝ} {L : ℕ} (W : Wide E δ L)
include W

theorem length : 0 < (L:ℝ) :=
  pos_of_mul_pos_right (by linarith only [W.room,W.unit] : 0 < δ^4*L)
    (pow_nonneg W.pos.le _)

theorem earlier {j : ℕ} (hj : j ≤ 4) : 8*E ≤ δ^j*L :=
  W.room.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one W.pos.le W.tiny hj) (Nat.cast_nonneg _))

theorem pay : E ≤ δ*L := by
  have hh := W.earlier (by decide : 1 ≤ 4)
  rw [pow_one] at hh
  linarith only [hh,W.unit]

theorem step : 2+E/δ ≤ δ^2*L := by
  have hh : E/δ ≤ δ^2*L/2 := by
    apply (div_le_iff₀ W.pos).mpr
    linarith only [W.earlier (by decide : 3 ≤ 4),W.unit]
  linarith only [hh,W.unit,W.earlier (by decide : 2 ≤ 4)]

theorem costs : 2*E+E/δ^2 ≤ δ^2*L := by
  have hh : E/δ^2 ≤ δ^2*L/2 := by
    apply (div_le_iff₀ (pow_pos W.pos 2)).mpr
    linarith only [W.room,W.unit]
  linarith only [hh,W.unit,W.earlier (by decide : 2 ≤ 4)]

theorem shrink : δ^2*L ≤ δ*L :=
  mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left W.tiny W.pos.le])
    (Nat.cast_nonneg _)

end Wide

variable {P Q : ℕ → ℝ} {L a : ℕ} {m E δ : ℝ}

theorem find_contact (W : Wide E δ L) (hp : UnitData P) (hq : UnitData Q)
    (hv : (∑ j ∈ range L, |Q (j+1)-Q j|) ≤ E/δ)
    (h : ∀ i < L, |seg P (a+i) L-m*L| ≤ 2*δ^2*L) :
    ∃ t, a ≤ t ∧ t < a+L ∧
      m*seg Q 0 L-3*δ^2*L ≤ contact P Q L t ∧
      contact P Q L t ≤ m*seg Q 0 L+3*δ^2*L := by
  have hs (i : ℕ) : |contact P Q L (a+(i+1))-contact P Q L (a+i)| ≤ δ^2*L := by
    rw [←add_assoc]
    exact (contact_step hp hq L _).trans ((add_le_add le_rfl hv).trans W.step)
  have hq' : seg Q 0 L = ∑ i ∈ range L, Q i := by simp [seg]
  have hh : |(∑ i ∈ range L, contact P Q L (a+i))-m*seg Q 0 L*L| ≤
      2*δ^2*L*L := by
    rw [contact_average,hq',show m*(∑ i ∈ range L, Q i)*L =
      m*L*(∑ i ∈ range L, Q i) by ring,mul_sum,←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    have he := sum_le_sum (s:=range L) fun j hj => show
        |seg P (a+j) L*Q j-m*L*Q j| ≤ 2*δ^2*L by
      rw [←sub_mul,abs_mul,abs_of_nonneg (hq j).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hq j).2).trans (h j (mem_range.mp hj))
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm (L:ℝ)] at he
    exact he
  obtain ⟨i,hi,hu,hw⟩ := discrete_band (fun i => contact P Q L (a+i))
    (u:=m*seg Q 0 L-2*δ^2*L) (v:=m*seg Q 0 L+2*δ^2*L)
    (Nat.cast_pos.mp W.length) (by positivity : 0 ≤ δ^2*L) hs
    (by linarith only [(abs_le.mp hh).1]) (by linarith only [(abs_le.mp hh).2])
  exact ⟨a+i,Nat.le_add_right _ _,by omega,by linarith only [hu],by linarith only [hw]⟩

end Shear

end ReflectedPins
