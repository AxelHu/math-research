import EntropySecondOrder.Estimate

/-!
# Averaging the costs of the prescribed tests

After the weights are tilted, the common score and noise remainder
are counted exactly once. Each of the centered costs is counted at
most with its original weight.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (D : RealData w H L)

def Tests : Prop := ∀ j, Estimate (L j) D.full.M D.η (D.Q j)

def expense (s : J → ℝ) (j : J) : ℝ := ∫ t, value D.full.M D.η (D.Q j) (s j) t

theorem cost_budget {s p : J → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hp : ∑ j, p j = 1) (hw : ∀ j, p j * exp (2*s j) ≤ w j)
    (e : Tests D) : (∑ j, p j * expense D s j) ≤ H := by
  let T := fun j => value D.full.M D.η (D.Q j) (s j)
  have hi (j : J) (_ : j ∈ univ) : Integrable (fun t => p j * T j t) :=
    ((e j).integrable (hs j)).const_mul _
  have hb (t : ℝ) : (∑ j, p j * T j t) ≤ D.full.f t := by
    let B := (1-D.full.M t)^2 + D.η t
    calc
      _ ≤ ∑ j, (p j * B + w j * D.Q j t) := by
        refine sum_le_sum fun j _ => ?_
        change p j * (B + exp (2*s j)*D.Q j t) ≤ _
        rw [mul_add, ← mul_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hw j) (D.Q_nonneg j t)) _
      _ = B + ∑ j, w j * D.Q j t := by rw [sum_add_distrib, ← sum_mul, hp, one_mul]
      _ ≤ D.full.f t := by
        unfold B Profile.f
        linarith only [D.budget t]
  have he := integral_mono (integrable_finset_sum univ hi) (profile_integrable D.full) hb
  rw [integral_finset_sum univ hi,profile_integral] at he
  simp only [integral_const_mul] at he
  exact he

theorem expense_nonnegative (e : Tests D) {s : J → ℝ} (hs : ∀ j, 0 ≤ s j)
    (j : J) : 0 ≤ expense D s j :=
  integral_nonneg (fun t => ((e j).bounds (hs j) t).1)

theorem profile_nonnegative {h : ℝ} (P : Profile h) : 0 ≤ h :=
  (P.F_nonneg 0).trans (P.F_le 0)

end EntropySecondOrder
