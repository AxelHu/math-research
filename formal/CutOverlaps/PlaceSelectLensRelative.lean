import CutOverlaps.PlaceSelectLensPolar

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles


variable {A B a b : ℂ} {C L δ R₀ : ℝ}

/-- Normalize the discrepancy by the proposed derivative. The estimate
is relative to the first quotient, with no choice of logarithm. -/
theorem relative_division (nz : a ≠ 0) (live : b ≠ 0)
    (pos : 0 ≤ L) (pd : 0 ≤ δ)
    (high : ‖a‖ ≤ C*‖b‖)
    (slope : ‖a-b‖ ≤ L*δ*‖a‖) (gap : ‖A-B‖ ≤ R₀*δ*‖A‖) (cost : 0 ≤ R₀) :
    ‖A/a-B/b‖ ≤ C*(R₀+L)*δ*‖A/a‖ := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr live)
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ live]
  have e : A/a*b-B = (A-B) - A/a*(a-b) := by
    rw [mul_sub,div_mul_cancel₀ _ nz]
    ring
  rw [e]
  have id : ‖A/a‖*‖a‖ = ‖A‖ := by rw [←norm_mul,div_mul_cancel₀ _ nz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ R₀*δ*‖A‖ + ‖A/a‖*(L*δ*‖a‖) := add_le_add gap (mul_le_mul_of_nonneg_left slope (norm_nonneg _))
    _ = (R₀+L)*δ*‖A/a‖*‖a‖ := by rw [←id]; ring
    _ ≤ (R₀+L)*δ*‖A/a‖*(C*‖b‖) :=
      mul_le_mul_of_nonneg_left high (by positivity)
    _ = _ := by ring

variable {u D R : ℝ} {x y z w h j : ℂ}

def compareCost (E L M C R : ℝ) := (2*E+L*M+2)*C*R

/-- Cancel two linearized witnesses in the same input square. The gate
scale is retained until the conversion to logarithmic coordinates. -/
theorem compare_witness {E M : ℝ} (pd : 0 ≤ δ) (pu : 0 < u)
    (pe : 0 ≤ E) (pl : 0 ≤ L) (pm : 0 ≤ M) (pr : 0 ≤ R)
    (left : ‖a‖ ≤ C*D) (right : ‖b‖ ≤ C*D)
    (first : ‖x*a-h‖ ≤ E*‖a‖*u*δ) (second : ‖y*b-j‖ ≤ E*‖b‖*u*δ)
    (large : ‖h‖ ≤ M*‖a‖*u) (change : ‖h-j‖ ≤ L*δ*‖h‖)
    (same : ‖x-y‖ ≤ 2*u*δ) (far : u ≤ R * ‖x‖) :
    ‖a-b‖ ≤ compareCost E L M C R * D * δ := by
  have one := norm_sub_le_norm_sub_add_norm_sub (x*a) h (x*b)
  have two := norm_sub_le_norm_sub_add_norm_sub h j (x*b)
  have three := norm_sub_le_norm_sub_add_norm_sub j (y*b) (x*b)
  rw [norm_sub_rev j (y*b), norm_sub_rev (y*b) (x*b),←sub_mul,norm_mul] at three
  rw [←mul_sub,norm_mul] at one
  have extra := mul_le_mul_of_nonneg_right far (norm_nonneg (a-b))
  apply le_of_mul_le_mul_left _ pu
  have bound : ‖x‖*‖a-b‖ ≤
      E*(C*D)*u*δ + (L*δ*(M*(C*D)*u) + (E*(C*D)*u*δ + 2*u*δ*(C*D))) := by
    refine one.trans (add_le_add ?_ (two.trans (add_le_add ?_ (three.trans (add_le_add ?_ ?_)))))
    · exact first.trans (by gcongr)
    · exact change.trans (by gcongr; exact large.trans (by gcongr))
    · exact second.trans (by gcongr)
    · gcongr
  rw [mul_assoc] at extra
  exact extra.trans ((mul_le_mul_of_nonneg_left bound pr).trans_eq
    (by unfold compareCost; ring))

end Lens

end CutOverlaps.History.Sets
