import MovingExceptions.Fractional

/-! A finite stopping scale suffices. No integral representation of
a negative power, measurability of the pivots, or infinite family of
cylinders is needed. -/
noncomputable section
namespace MovingExceptions.Strips
open Finset

variable {K : ℕ} {D A ρ : ℝ}

def budget (K : ℕ) (D : ℝ) (G : ℕ → Prop) : ℝ :=
  1 + ∑ j ∈ range K, D^(j+1) * miss (G j)

theorem budget_one (G : ℕ → Prop) (hD : 0 ≤ D) : 1 ≤ budget K D G :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hD _) (miss_nonneg _))

theorem first_success (G : ℕ → Prop) (hD : 0 ≤ D) :
    ∃ j ≤ K, (j = K ∨ G j) ∧ D^j ≤ budget K D G := by
  classical
  have h : ∃ j, j = K ∨ G j := ⟨K,Or.inl rfl⟩
  let j := Nat.find h
  have hj : j ≤ K := Nat.find_min' h (Or.inl rfl)
  refine ⟨j,hj,Nat.find_spec h,?_⟩
  by_cases hz : j = 0
  · rw [hz,pow_zero]
    exact budget_one G hD
  have hbad : ¬G (j-1) := fun hg => Nat.find_min h (show j-1 < j by omega) (Or.inr hg)
  have hb : miss (G (j-1)) = 1 := by simp [miss,hbad]
  unfold budget
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply le_trans _ (single_le_sum (f:=fun i => D^(i+1)*miss (G i))
    (fun i _ => mul_nonneg (pow_nonneg hD _) (miss_nonneg _))
    (mem_range.mpr (show j-1 < K by omega)))
  dsimp only
  rw [hb,mul_one,show j-1+1 = j by omega]

theorem finite_geometric (h : 0 ≤ ρ) (h' : ρ < 1) (K : ℕ) :
    ∑ j ∈ range K, ρ^j ≤ 1/(1-ρ) := by
  apply (le_div_iff₀ (sub_pos.mpr h')).mpr
  linarith [geom_sum_mul ρ K,pow_nonneg h K]

variable {ι : Type*} [Fintype ι]

theorem budget_mean (w : ι → ℝ) (hsum : ∑ i, w i ≤ 1)
    (G : ι → ℕ → Prop) (hD : 0 ≤ D) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (h : D*ρ < 1)
    (hbad : ∀ j < K, ∑ i, w i * miss (G i j) ≤ A*ρ^j) :
    ∑ i, w i * budget K D (G i) ≤ 1 + D*A*(1/(1-D*ρ)) := by
  simp only [budget,mul_add,mul_one,sum_add_distrib,mul_sum]
  apply add_le_add hsum
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range K, D^(j+1) * ∑ i, w i * miss (G i j) := by
      simp_rw [mul_left_comm (w _) (D^(_+1)),mul_sum]
    _ ≤ ∑ j ∈ range K, D^(j+1) * (A*ρ^j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hbad j (mem_range.mp hj)) (pow_nonneg hD _)
    _ = D*A*∑ j ∈ range K, (D*ρ)^j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finite_geometric (mul_nonneg hD hρ) h K) (mul_nonneg hD hA)

end MovingExceptions.Strips
