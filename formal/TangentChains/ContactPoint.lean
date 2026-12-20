import TangentChains.MovingRow

/-! For the moving supports the last cut wins strictly against all
other cuts, including when there are only two coordinates. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ} {t : ℝ}

theorem support_first (ht : 0 ≤ t) (j : Fin n) (hj : j.val = 0) :
    supportPoint t j ≤ 0 := by
  have hn (i : Fin n) : moving t i j ≤ 0 := by
    rw [moving,tilt,if_pos hj,if_pos (show j ≤ i by omega)]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ht _)
  rw [supportPoint,← Finset.add_sum_erase _ _ (Finset.mem_univ j),moving_self,tilt,if_pos hj,
    center,if_pos hj]
  have he := Finset.sum_nonpos (s := Finset.univ.erase j) (fun i _ => hn i)
  linarith only [he]

theorem support_middle (ht : 0 ≤ t) (hb : t < 1/2) (j : Fin n)
    (hj : j.val ≠ 0) (hu : j.val + 1 < n) : 1 ≤ supportPoint t j := by
  let k : Fin n := ⟨j.val+1,hu⟩
  have hkval : k.val = j.val + 1 := rfl
  have hk : k ≠ j := by omega
  have he : moving t k j = rho t * t := by
    rw [moving,if_pos (show j ≤ k by omega),tilt,if_neg hj,
      show k.val - j.val = 1 by omega,pow_one]
  have hn (i : Fin n) : 0 ≤ moving t i j := by
    unfold moving
    split
    · rw [tilt,if_neg hj]
      exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg ht _)
    exact le_rfl
  rw [supportPoint,center,if_neg hj,zero_add,← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩),moving_self,
    tilt,if_neg hj,he,← add_assoc]
  exact (rho_two ht hb).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hn i)))

theorem support_last (t : ℝ) (hn : 2 ≤ n) (k : Fin n) (hk : k.val+1 = n) :
    supportPoint t k = rho t := by
  rw [supportPoint,center,if_neg (show k.val ≠ 0 by omega),zero_add,Finset.sum_eq_single k]
  · rw [moving_self,tilt,if_neg (show k.val ≠ 0 by omega)]
  · intro j _ hj
    exact if_neg (show ¬k ≤ j by omega)
  · simp

theorem support_strict (ht : 0 < t) (hb : t < 1/2) (hn : 2 ≤ n) (k : Fin n)
    (hk : k.val+1 = n) :
    0 < form k 1 (supportPoint t) ∧
      (∀ i : Fin n, i ≠ k → form i 1 (supportPoint t) ≤ 0) ∧
      (supportPoint t : Vec n) ≠ mark := by
  refine ⟨?_,?_,?_⟩
  · rw [form,if_neg (show k.val ≠ 0 by omega),support_last t hn k hk]
    exact sub_pos.mpr (rho_small ht hb)
  · intro i hi
    by_cases h : i.val = 0
    · rw [form,if_pos h]
      exact support_first ht.le _ h
    rw [form,if_neg h]
    exact sub_nonpos.mpr (support_middle ht.le hb _ h (by omega))
  intro he
  have hh := congrFun he k
  rw [support_last t hn k hk,mark,center,orientation,if_neg (show k.val ≠ 0 by omega),
    if_neg (show k.val ≠ 0 by omega),zero_add] at hh
  exact (rho_small ht hb).ne hh

end TangentChains.Marked
