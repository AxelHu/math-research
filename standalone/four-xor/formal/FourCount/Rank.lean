module

public import FourCount.Avoid

@[expose] public section

open Module

namespace FourCount

noncomputable section

variable {n : ℕ}

lemma dim_space (n : ℕ) : finrank F (Space n) = n := by
  simp [Space]

lemma dim_matrix_range (C : Mat n) :
    finrank F (LinearMap.range (Matrix.toLin' C)) = C.rank :=
  C.finrank_range_mulVecLin

lemma small_kernels (H C : Mat n) (hH : IsUnit H)
    (hc : C.transpose * H + H * C = H) :
    let T := Matrix.toLin' C
    2 * finrank F (LinearMap.ker T) ≤ n ∧
    2 * finrank F (LinearMap.ker (LinearMap.id - T)) ≤ n := by
  have hr : (1 - C).rank = C.rank := by
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
    have hh : H * (1 - C) = C.transpose * H := by
      rw [mul_sub, mul_one, sub_eq_iff_eq_add, hc]
    have he := congrArg Matrix.rank hh
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet,
        Matrix.rank_transpose] at he
    exact he
  let T := Matrix.toLin' C
  let S : Space n →ₗ[F] Space n := LinearMap.id - T
  let A := LinearMap.ker T
  let B := LinearMap.ker S
  have hd : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨ha,hb⟩ := Submodule.mem_inf.mp hx
    change T x = 0 at ha
    change x - T x = 0 at hb
    rw [ha, sub_zero] at hb
    rw [hb]
    exact zero_mem _
  have he := A.finrank_sup_add_finrank_inf_eq B
  rw [hd, finrank_bot, add_zero] at he
  have hl := (A ⊔ B).finrank_le
  rw [dim_space, he] at hl
  have hc' := (Matrix.toLin' C).finrank_range_add_finrank_ker
  have ht' := (Matrix.toLin' (1 - C)).finrank_range_add_finrank_ker
  rw [dim_matrix_range, dim_space] at hc' ht'
  have ho : Matrix.toLin' (1 : Mat n) = LinearMap.id := Matrix.mulVecLin_one
  rw [hr, map_sub, ho] at ht'
  change C.rank + finrank F A = n at hc'
  change C.rank + finrank F B = n at ht'
  change 2 * finrank F A ≤ n ∧ 2 * finrank F B ≤ n
  constructor <;> linarith only [hl, hc', ht']

end

end FourCount
