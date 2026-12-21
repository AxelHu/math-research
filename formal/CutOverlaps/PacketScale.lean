import CutOverlaps.PacketCoordinates

/-! The shortness assumption on the original Euclidean summands
controls every phase difference in the frequency cube. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {K I : Type*} [Fintype K] [Fintype I] {m M : ℕ}
variable {p : Fin m → Law (Space K)} (U : Space K ≃ₗᵢ[ℝ] Space I)

include U in
theorem same_dim : Fintype.card I = Fintype.card K := by
  have h := U.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace,finrank_euclideanSpace] at h
  exact h.symm

theorem frequency_norm (u v : Cube I M) :
    ‖(WithLp.toLp 2 (freq u - freq v) : Space I)‖ ≤ extent I * M := by
  have pos : 0 ≤ extent I * M := by unfold extent; positivity
  apply (sq_le_sq₀ (norm_nonneg _) pos).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,extent,Real.sq_sqrt (Nat.cast_nonneg _)]
  have each (j : I) : ‖freq u j - freq v j‖^2 ≤ (M:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mpr
    have a := Nat.cast_le (α := ℝ) |>.mpr (u j).isLt.le
    have b := Nat.cast_le (α := ℝ) |>.mpr (v j).isLt.le
    rw [abs_le]
    unfold freq
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u j).val,
      Nat.cast_nonneg (α := ℝ) (v j).val]
  exact (sum_le_sum fun j _ => each j).trans_eq (by simp)

theorem short_arr (hs : short p M) : small (arr U p) M := by
  intro u v i a b
  let t := freq u - freq v
  have one (a : Fin (p i).size) : |projected (arr U p) t i a| ≤ 1/2 := by
    change |arg t (U ((p i).value a))| ≤ 1/2
    rw [read_arg]
    apply le_trans (abs_real_inner_le_norm _ _)
    rw [U.symm.norm_map]
    have bd := frequency_norm u v
    rw [extent,same_dim U] at bd
    apply le_trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
    have h := hs i a
    rw [extent] at h
    linarith
  exact (abs_sub _ _).trans (by linarith [one a,one b])

theorem sum_arr (x : Samples p) :
    packetSum (arr U p) x = (U (aggregate p x)).ofLp := by
  rw [packetSum,aggregate,map_sum]
  generalize (univ : Finset (Fin m)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,ih]
    rfl

theorem coordinate_upper {r : I → ℝ} (hd : aligned p U r) (he : energy p ≤ 2)
    (j : I) : Real.sqrt (r j) ≤ 2 := by
  have h := single_le_sum (s := univ) (fun i _ => eigen_nonneg U hd i) (mem_univ j)
  rw [eigen_sum U hd] at h
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)

theorem largest_lower {r : I → ℝ} (he : 1 ≤ energy p) (hd : aligned p U r)
    (j : I) (maximal : ∀ l, r l ≤ r j) :
    1 ≤ (Fintype.card I:ℝ) * r j := by
  rw [←eigen_sum U hd] at he
  refine he.trans ((sum_le_sum fun i _ => maximal i).trans_eq ?_)
  simp

end CutOverlaps.Dictionary.Packet
