import MovingExceptions.MinorWitness
import MovingExceptions.BadWeight

/-! The moving columns are evaluated on the projected parameter
directions. A single bad frequency can be used for every continuation
of a cylinder and every subspace chosen by earlier letters. -/
noncomputable section
namespace MovingExceptions.Strips

open Module MeasureTheory Function Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {I Z : Type*} [Fintype I] [Fintype Z]

def row (D : Fin k → E →L[ℝ] ℝ) (θ : Fin k → ℝ) : E →L[ℝ] ℝ := ∑ i, θ i • D i

theorem eval_row (D : Fin k → E →L[ℝ] ℝ) (θ : Fin k → ℝ) (v : E) :
    row D θ v = ∑ a, θ a * D a v := by
  simp [row,ContinuousLinearMap.sum_apply]

theorem row_bound {D : Fin k → E →L[ℝ] ℝ} {θ : Fin k → ℝ} {H B : ℝ}
    (hD : ∀ i, ‖D i‖ ≤ B) (hθ : ∀ i, |θ i| ≤ H) :
    ‖row D θ‖ ≤ k*(H*B) := by
  calc
    _ ≤ ∑ i, ‖θ i • D i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin k, H*B := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hθ i) (hD i) (norm_nonneg _) ((abs_nonneg _).trans (hθ i))
    _ = _ := by simp

def columns (D : Z → Fin k → E →L[ℝ] ℝ) (u : I → E) (i : I × Z) (a : Fin k) : ℝ :=
  D i.2 a (u i.1)

def Visible (k : ℕ) (I : Type*) [Fintype I] (B h p : ℝ) : Prop :=
  ∀ (V : I → Fin k → ℝ) (θ : Fin k → ℝ) (x : ℝ), (∀ i a, |V i a| ≤ B) →
    (∃ a, h ≤ |θ a|) → 0 ≤ x → x^2 < minors V → ∃ i, p*x ≤ |∑ a, θ a * V i a|

theorem pivot_of_minors {S : Set E} {J : Submodule ℝ E} {B H h p r : ℝ}
    {D : Z → Fin k → E →L[ℝ] ℝ} {θ : Fin k → ℝ} {u : I → E}
    (hp : Visible k (I × Z) B h p)
    (hD : ∀ z a, ‖D z a‖ ≤ B) (hθ : ∀ i, |θ i| ≤ H) (hl : ∃ i, h ≤ |θ i|)
    (hu : ∀ i, u i ∈ J ∧ ‖u i‖ ≤ 1)
    (hs : ∀ z, ∃ c, ∀ x ∈ S, |row (D z) θ x - c| ≤ r) (j : ℕ)
    (hm : ((2:ℝ)^j)⁻¹ ^ 2 < minors (columns D u)) :
    Pivot S (k*(H*B)) (p/2^j) r J := by
  have hz : ∀ i a, |columns D u i a| ≤ B := by
    rintro ⟨i,z⟩ a
    rw [columns,← Real.norm_eq_abs]
    exact ((D z a).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hu i).2).trans (hD z a))
  obtain ⟨⟨i,z⟩,hw⟩ := hp _ θ _ hz hl (by positivity) hm
  obtain ⟨c,hc⟩ := hs z
  refine ⟨row (D z) θ,c,u i,row_bound (hD z) hθ,hc,(hu i).1,(hu i).2,?_⟩
  rw [div_eq_mul_inv,eval_row]
  exact hw

end MovingExceptions.Strips
