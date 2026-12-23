import CutOverlaps.PlaceSelectDiag
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open Topology

variable {a b : ℂ} {D : Finset Mat} {A B C P : Mat}

theorem off_axis (small : ‖b‖ < ‖a‖) (X Y : Mat) (i j : Fin 2)
    (x : X i 0 ≠ 0) (y : Y 0 j ≠ 0) :
    ∀ᶠ m : ℕ in atTop, (X * diag2 (a^m) (b^m) * Y) i j ≠ 0 := by
  have p := (norm_nonneg b).trans_lt small
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖b/a‖ < 1 by rw [norm_div]; exact (div_lt_one p).mpr small)
  have t := (lim.mul_const (X i 1 * Y 1 j)).const_add (X i 0 * Y 0 j)
  rw [zero_mul,add_zero] at t
  filter_upwards [t.eventually (eventually_ne_nhds (mul_ne_zero x y))] with m hm
  have am := pow_ne_zero m (norm_pos_iff.mp p)
  rw [mul_entry,diag_right,diag_right]
  have eq : X i 0 * a^m * Y 0 j + X i 1 * b^m * Y 1 j =
      a^m * (X i 0 * Y 0 j + (b/a)^m * (X i 1 * Y 1 j)) := by
    rw [div_pow]
    field_simp
  exact eq.symm ▸ mul_ne_zero am hm

/-- A maps the two coordinate axes to themselves. B sends the first
off both axes, and C sends neither to the second. These one-sided
conditions suffice for the required two-sided displacement. -/
theorem dense_of_moves (ha : A ∈ words D) (hb : B ∈ words D) (hc : C ∈ words D)
    (p : P.det ≠ 0) (small : ‖b‖ < ‖a‖) (e : P⁻¹ * A * P = diag2 a b)
    (x : ∀ i, (P⁻¹ * B * P) i 0 ≠ 0) (y : ∀ j, (P⁻¹ * C * P) 0 j ≠ 0) :
    DensePair D := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ i j,
      ((P⁻¹ * B * P) * diag2 (a^m) (b^m) * (P⁻¹ * C * P)) i j ≠ 0 := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      off_axis small _ _ i j (x i) (y j)
  obtain ⟨m,hm⟩ := h.exists
  refine ⟨A,ha,B*A^m*C,mul_mem (mul_mem hb (pow_mem ha m)) hc,P,p,a,b,small,e,?_⟩
  rw [← diag_exponents p e] at hm
  simpa only [mul_assoc,coadj_assoc p] using hm

end CutOverlaps.PlaceSelect
