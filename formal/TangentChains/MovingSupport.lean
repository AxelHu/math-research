import TangentChains.MovingRow

/-! Supporting hyperplanes of the moving contacts. The ℓ-th
projection of the normal has length exactly t^(n-ℓ). -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ} {t : ℝ}

def radius (t : ℝ) (i : Fin n) := t^(n-1-i.val)

def normal (t : ℝ) (i : Fin n) := radius t i * tilt t i

def height (n : ℕ) (t : ℝ) :=
  pairing (normal t : Vec n) center + ∑ i : Fin n, radius t i

theorem projection (t : ℝ) {i : Fin n} {z : Vec n} (hz : ∀ j, i < j → z j = 0) :
    pairing (normal t) z = radius t i * pairing (moving t i) z := by
  rw [pairing,pairing,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rcases le_or_gt j i with h|h
  · rw [normal,moving,if_pos h,radius,radius,
      show n-1-j.val = (n-1-i.val)+(i.val-j.val) by omega,pow_add]
    ring
  rw [hz j h]
  ring

theorem decomposition (t : ℝ) {y : Vec n} {z : Fin n → Vec n}
    (he : ∀ j, y j = center j + ∑ i, z i j) :
    pairing (normal t) y = pairing (normal t : Vec n) center +
      ∑ i, pairing (normal t) (z i) := by
  simp only [pairing,he,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem supporting (ht : 0 ≤ t) (hb : t < 1/2) {y : Vec n} (hy : y ∈ body n) :
    pairing (normal t) y ≤ height n t := by
  obtain ⟨z,hz,he⟩ := hy
  rw [decomposition t he,height]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro i _
  rw [projection t (hz i).2]
  exact mul_le_of_le_one_right (pow_nonneg ht _) (unit_pair (moving_sq ht hb i) (hz i).1).1

theorem contact (n : ℕ) (ht : 0 ≤ t) (hb : t < 1/2) :
    pairing (normal t : Vec n) (supportPoint t) = height n t := by
  have he (j : Fin n) : supportPoint t j = center j + ∑ i, moving t i j := rfl
  rw [decomposition t he,height]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i _
  have hp : pairing (moving t i) (moving t i) = 1 := by
    simpa only [pairing,sq,pow_two] using moving_sq ht hb i
  rw [projection t (i := i) (z := moving t i) (fun _ hj => if_neg (not_le.mpr hj)),hp,mul_one]

theorem base_radius (k : Fin n) (hk : k.val+1 = n) (i : Fin n) :
    radius 0 i = if i = k then 1 else 0 := by
  by_cases hi : i = k
  · rw [if_pos hi,radius,show n-1-i.val = 0 by omega,pow_zero]
  rw [if_neg hi,radius,zero_pow (show n-1-i.val ≠ 0 by omega)]

theorem base_normal (k : Fin n) (hk : k.val+1 = n) : (normal 0 : Vec n) = row k := by
  funext i
  rw [normal,base_radius k hk]
  by_cases hi : i = k
  · subst i
    simp [row,tilt,orientation,rho]
  simp [row,hi]

theorem base_height (hn : 2 ≤ n) (k : Fin n) (hk : k.val+1 = n) :
    height n 0 = 1 := by
  rw [height,base_normal k hk,row_pair,center,if_neg (show k.val ≠ 0 by omega),mul_zero,zero_add]
  simp [base_radius k hk]

theorem normal_continuous (i : Fin n) : Continuous (fun t => normal t i) := by
  unfold normal radius tilt
  apply (continuous_pow _).mul
  by_cases hi : i.val = 0
  · simp only [if_pos hi]
    exact continuous_const
  simp only [if_neg hi,rho]
  exact (continuous_const.sub (continuous_pow 2)).sqrt

theorem pairing_continuous (z : Vec n) :
    Continuous (fun t => pairing (normal t) z) :=
  continuous_finset_sum _ fun i _ => (normal_continuous i).mul continuous_const

theorem height_continuous (n : ℕ) : Continuous (height n) :=
  (pairing_continuous (center : Vec n)).add
    (continuous_finset_sum _ fun i _ => continuous_pow (n-1-i.val))

end TangentChains.Marked
