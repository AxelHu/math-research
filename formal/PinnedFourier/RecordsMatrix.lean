import Mathlib.Tactic

/-! Elementary linear inversion in dimension four. Unit row vectors
only enter through the bound one on the absolute values of entries. -/

open Finset Matrix
noncomputable section
namespace PinnedFourier.Records

abbrev Four := Fin 4
abbrev Frame := Matrix Four Four ℝ

theorem det_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ 6 := by
  rw [Matrix.det_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin 3), (1 : ℝ) := by
      refine sum_le_sum fun σ _ => ?_
      have hmul : |∏ i, A (σ i) i| ≤ 1 := by
        rw [abs_prod]
        exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => ha _ i)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
        simpa [he,Units.smul_def] using hmul
    _ = _ := by norm_num [Fintype.card_perm,Nat.factorial]

theorem adjugate_bound {A : Frame} (ha : ∀ i j, |A i j| ≤ 1) (i j : Four) :
    |A.adjugate i j| ≤ 6 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
  simp only [abs_neg,abs_one,one_pow,one_mul]
  exact det_three fun _ _ => ha _ _

theorem inverse_coordinate {A : Frame} (ha : ∀ i j, |A i j| ≤ 1)
    {z : Four → ℝ} (hz : ∀ i, |A.mulVec z i| ≤ 1) (j : Four) :
    |A.det| * |z j| ≤ 24 := by
  have h : A.adjugate.mulVec (A.mulVec z) = A.det • z := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [← abs_mul,← smul_eq_mul,← Pi.smul_apply,← h]
  change |∑ i, A.adjugate j i * A.mulVec z i| ≤ 24
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Four, (6 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      simpa using mul_le_mul (adjugate_bound ha j i) (hz i) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num [Four]

theorem floor_diff {u v e : ℝ} (he : ⌊u + e⌋ = ⌊v + e⌋) : |u - v| ≤ 1 := by
  have h₁ := Int.floor_le (u + e)
  have h₂ := Int.lt_floor_add_one (u + e)
  rw [he] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith [Int.floor_le (v+e)],
    by linarith [Int.lt_floor_add_one (v+e)]⟩

def latticePoint (x : Four → ℤ) : Four → ℝ := fun i => x i

theorem lattice_gap {A : Frame} (ha : ∀ i j, |A i j| ≤ 1)
    {κ : ℝ} (hk : 0 < κ) (hd : κ ≤ |A.det|) {x y : Four → ℤ} {e : Four → ℝ}
    (he : ∀ i, ⌊A.mulVec (latticePoint x) i + e i⌋ =
      ⌊A.mulVec (latticePoint y) i + e i⌋) (i : Four) :
    |x i - y i| ≤ (⌈24 / κ⌉₊ : ℤ) := by
  have hz : ∀ j, |A.mulVec (latticePoint x - latticePoint y) j| ≤ 1 := by
    intro j
    rw [mulVec_sub,Pi.sub_apply]
    exact floor_diff (he j)
  have hdiff := (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans
    (inverse_coordinate ha hz i)
  have hceil := ((le_div_iff₀' hk).mpr hdiff).trans (Nat.le_ceil (24 / κ))
  simp only [Pi.sub_apply,latticePoint] at hceil
  exact_mod_cast hceil

end PinnedFourier.Records
