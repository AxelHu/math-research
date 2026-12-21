import ReflectedPins.Joint

/-! The finite endpoint inequality, without any assumptions on regular spacing of active centres. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def thresholdCost (n : ℕ) (p q E C r : ℝ) :=
  2*chargeCost n p q E C r+2*C+(6+3*C)*E

namespace Rows
namespace Joint

variable {n b : ℕ} {p q E s t C r : ℝ} {R : Rows n p q E} (T : R.Joint s t)
include T

theorem last (hb : b ∈ R.S) (hmax : ∀ i ∈ R.S, i ≤ b)
    (g : Gain p q C r) (hc : R.Gap C r) :
    critical (p+1) s t C*n+rate p q*((n:ℝ)-2*b) ≤ thresholdCost n p q E C r := by
  have hs : R.S.filter (fun i => i ≤ b) = R.S :=
    filter_eq_self.mpr hmax
  have he := R.right_count hb
  rw [hs] at he
  have ht := T.tail (R.stop b hb) (fun i hi => by have := hmax i hi;omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  have h := R.finite_charge g hc hb
  unfold z at h
  have hh := T.amount
  rw [he] at hh
  unfold critical rate thresholdCost
  linarith only [h,T.source,ht,mul_le_mul_of_nonneg_left hh g.charge]

theorem finite_threshold (ht : p/2 ≤ t) (g : Gain p q C r) (hc : R.Gap C r) :
    critical (p+1) s t C*n ≤ thresholdCost n p q E C r := by
  by_cases hs : R.S.Nonempty
  · let b := R.S.max' hs
    have hb : b ∈ R.S := max'_mem _ hs
    have h : 0 ≤ (n:ℝ)-2*b := sub_nonneg.mpr (by exact_mod_cast R.stop b hb)
    linarith only [T.last hb (fun i hi => le_max' R.S i hi) g hc,mul_nonneg g.pos.le h]
  · have hh := T.amount
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero] at hh
    have hn := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
    unfold critical thresholdCost
    linarith only [hh,hn,mul_le_mul_of_nonneg_left hh g.charge,
      g.charge,R.block_nn g,R.base_cost g]

end Joint
end Rows

end ReflectedPins
