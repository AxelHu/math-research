import RareLevels.Sample
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
The raw cost accepts all 3^6 choices of a column for each row, even
choices at zero entries. The final comparison uses the supremum of
the binary ratios. In a binary indicator table the two singleton
masses and the common atom give exactly the four effective entries
A,B,U,V. We even allow U and V to vanish independently.
-/

noncomputable section
namespace RareLevels.Sample

def take (i j : Fin 3) (v : ℝ) := if i = j then v else 0

def col₁ (σ : Fin 6 → Fin 3) :=
  (take (σ 0) 0 (4052/257) + take (σ 1) 0 (30/257) + take (σ 2) 0 (30/257)) * (1/16)
def col₂ (σ : Fin 6 → Fin 3) :=
  take (σ 1) 1 (30/257) + take (σ 3) 1 (1/640) + take (σ 5) 1 (3/1280)
def col₃ (σ : Fin 6 → Fin 3) :=
  take (σ 2) 2 (30/257) + take (σ 4) 2 (1/640) + take (σ 5) 2 (3/1280)

def assignedCost (σ : Fin 6 → Fin 3) := col₁ σ ^ 2 + col₂ σ ^ 2 + col₃ σ ^ 2

theorem take_nonneg (i j : Fin 3) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ take i j v := by
  unfold take
  split
  · exact hv
  · exact le_rfl

theorem take_le (i j : Fin 3) {v : ℝ} (hv : 0 ≤ v) : take i j v ≤ v := by
  unfold take
  split
  · exact le_rfl
  · exact hv

theorem first_bound (σ : Fin 6 → Fin 3) :
    col₁ σ ≤ 1 - ((if σ 1 = 1 then 1 else 0) +
      (if σ 2 = 2 then 1 else 0)) * (1/16) * (30/257) := by
  have h₁ (i : Fin 3) :
      take i 0 (30/257) + (if i = 1 then 1 else 0) * (30/257) ≤ 30/257 := by
    fin_cases i <;> norm_num [take]
  have h₂ (i : Fin 3) :
      take i 0 (30/257) + (if i = 2 then 1 else 0) * (30/257) ≤ 30/257 := by
    fin_cases i <;> norm_num [take] <;> simp +decide
    norm_num
  unfold col₁
  linarith only [take_le (σ 0) 0 (by norm_num : (0:ℝ) ≤ 4052/257),h₁ (σ 1),h₂ (σ 2)]

theorem every_choice (σ : Fin 6 → Fin 3) : assignedCost σ ≤ cost := by
  have h₁ : 0 ≤ col₁ σ := by
    unfold col₁
    exact mul_nonneg (add_nonneg (add_nonneg (take_nonneg _ _ (by norm_num))
      (take_nonneg _ _ (by norm_num))) (take_nonneg _ _ (by norm_num))) (by norm_num)
  have h₂ : 0 ≤ col₂ σ := add_nonneg (add_nonneg (take_nonneg _ _ (by norm_num))
    (take_nonneg _ _ (by norm_num))) (take_nonneg _ _ (by norm_num))
  have h₃ : 0 ≤ col₃ σ := add_nonneg (add_nonneg (take_nonneg _ _ (by norm_num))
    (take_nonneg _ _ (by norm_num))) (take_nonneg _ _ (by norm_num))
  have hz (i : Fin 3) :
      take i 2 (3/1280) ≤ if i = 1 then 0 else 3/1280 := by
    fin_cases i <;> norm_num [take] <;> simp +decide
    norm_num
  have h := exact_cost.1 (decide (σ 1 = 1)) (decide (σ 2 = 2)) (decide (σ 5 = 1))
  simp only [score,decide_eq_true_eq] at h
  apply le_trans _ h
  refine add_le_add (add_le_add (pow_le_pow_left₀ h₁ (first_bound σ) _)
    (pow_le_pow_left₀ h₂ ?_ _)) (pow_le_pow_left₀ h₃ ?_ _)
  · exact add_le_add (add_le_add le_rfl (take_le _ _ (by norm_num))) le_rfl
  · exact add_le_add (add_le_add le_rfl (take_le _ _ (by norm_num))) (hz (σ 5))

theorem attained_cost : IsGreatest (Set.range assignedCost) cost := by
  refine ⟨⟨![0,0,0,1,2,1],?_⟩,?_⟩
  · norm_num [assignedCost,col₁,col₂,col₃,take,cost]
    simp +decide
    norm_num
  · rintro _ ⟨σ,rfl⟩
    exact every_choice σ

def binaryRatios : Set ℝ :=
  {t | ∃ A B U V D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 < D ∧
    (A+U)^2+B^2 ≤ D ∧ A^2+(B+V)^2 ≤ D ∧
    t = (Real.sqrt (1-ε/2)*A + Real.sqrt (ε/2)*B +
      Real.sqrt ((Real.sqrt (1-ε/2)*U)^2+(Real.sqrt (ε/2)*V)^2))^2 / D}

theorem binaryRatios_nonempty : binaryRatios.Nonempty := by
  refine ⟨_,1,0,0,0,1,by norm_num,le_rfl,le_rfl,le_rfl,by norm_num,
    by norm_num,by norm_num,rfl⟩

theorem ratio_upper : sSup binaryRatios ≤ pairCap := by
  apply csSup_le binaryRatios_nonempty
  rintro _ ⟨A,B,U,V,D,ha,hb,hu,hv,hD,h₁,h₂,rfl⟩
  exact pair_upper ha hb hu hv hD h₁ h₂

theorem beats_two : IsGreatest (Set.range assignedCost) cost ∧
    2*(sSup binaryRatios-1) < rootValue^2/cost-1 := by
  refine ⟨attained_cost,?_⟩
  have he : 0 < ε := by norm_num [ε]
  linarith only [he,separation.1,separation.2,ratio_upper]

end RareLevels.Sample
