import IrregularPins.RankSlots

/-! Raw chart data for candidate rows. No aggregate entropy or omissions budget is supplied. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {X Θ F I U B O V : Type*} [Fintype X] [Fintype Θ]
  [Fintype F] [Fintype I] [Fintype U] [Fintype B] [Fintype O]
  {d J H L n i : ℕ} {b K u : ℝ} {T : Tilt (X × Θ) O H} {A : Tubes (X × Θ) V d}
  {ρ : Law X} {κ : Law Θ} {Yd Yu : X × Θ → U} {Vd : Θ → B}
  {p s t η C₀ : ℝ}

structure Draft (F I : Type*) [Fintype F] [Fintype I]
    (h : 0 < T.delta) (S : Schedule T A J L b K u)
    (ρ : Law X) (κ : Law Θ) (Yd Yu : X × Θ → U) (Vd : Θ → B)
    (n i : ℕ) (p s t η C₀ : ℝ) where
  width : ℕ
  step : A.step i = width+1
  C : ℝ
  nonneg : 0 ≤ C
  long : 3*C+2*log 2 ≤ (η/2)*bits (width+1)
  rows : Fin (width+1) → Residue F I ρ κ (T.law h) T.E Yd Yu Vd p s t
    (bits n) (bits (width+1)) C (exp K) (η*bits n) (η*bits n) (η*bits n) C₀
  fits : ∀ r, ∀ j < (rows r).J, slot r (rows r).J j < J
  labels : ∀ r, ∀ j < (rows r).J,
    let a := slot r (rows r).J j
    (rows r).inside j = S.near h i a ∧
    (rows r).stable j = S.good a ∧
    (rows r).bad j = S.bad h i a

namespace Draft

variable {h : 0 < T.delta} {S : Schedule T A J L b K u}
  (D : Draft F I h S ρ κ Yd Yu Vd n i p s t η C₀)

theorem sum_le :
    (∑ r, (D.rows r).spent) ≤ ∑ j ∈ range J, S.charge h i j := by
  apply le_trans _ (slot_sum (fun r => (D.rows r).J) D.fits
    (S.charge h i) (S.nonneg_charge h i))
  apply le_of_eq
  refine sum_congr rfl fun r _ => sum_congr rfl fun j hj => ?_
  obtain ⟨he,ht,hb⟩ := D.labels r j (mem_range.mp hj)
  dsimp only
  rw [he,ht,hb]
  rfl

theorem scale {x y : ℝ} (hxy : x ≤ y) (w : ℕ) :
    x * bits w ≤ (w:ℝ)*(y*log 2) := by
  unfold bits
  rw [←mul_assoc,←mul_assoc,mul_comm (w:ℝ) y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _))
    (log_nonneg (by norm_num))

include D in
theorem supply {δ : ℝ} (hj : J ≤ n)
    (hd : δ ≤ 1) (hp : (p+2)*δ ≤ η/2) (hu : (22+6*(d:ℝ))*u ≤ δ*n)
    (hm : ∑ j ∈ range J, S.charge h i j ≤ (22+6*(d:ℝ))*u) :
    Nonempty (Rows F I ρ κ (T.law h) T.E Yd Yu Vd p s t (bits n)
      (exp K) (η*bits n) (η*bits n) (η*bits n) C₀ (η*bits n)) := by
  refine ⟨⟨D.width,D.C,δ,D.nonneg,D.rows,?_,?_,?_⟩⟩
  · exact scale ((slot_length (fun r => (D.rows r).J) D.fits).trans
      (Nat.cast_le.mpr hj)) _
  · rw [show δ*bits n = δ*(n:ℝ)*log 2 by rw [bits,mul_assoc]]
    exact scale (D.sum_le.trans (hm.trans hu)) _
  · exact block_error_small (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
      (bits_pos (Nat.succ_pos _)) hd D.nonneg hp D.long

end Draft

end IrregularPins.Persist
