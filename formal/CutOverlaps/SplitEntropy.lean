import CutOverlaps.SplitAtoms

/-! The cost of adding a finite label is bounded by the
expected length of any fixed ideal code for that label. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Split

variable {E D : Type*} (p : Law E) (σ : Fin p.size → D)

def labelCost := ∑ t : Tags σ, mass p σ t * bits (mass p σ t)

theorem reveal : p.information ≤ labelCost p σ +
    ∑ t : Tags σ, mass p σ t * (child p σ t).information := by
  rw [Law.formula,←average p σ (fun i => bits (p.fiber i)),labelCost,←sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (conditional_price p σ t) (pos p σ t).le

theorem by_tag (f : D → ℝ) :
    ∑ t : Tags σ, mass p σ t * f t.val = ∑ i, p.weight i*f (σ i) := by
  rw [←partition σ (fun i => p.weight i*f (σ i))]
  refine sum_congr rfl ?_
  intro t _
  rw [mass,sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have eq : σ i = t.val := congrArg Subtype.val ((mem σ t i).mp hi)
  rw [eq]

theorem code (q : D → ℝ) (positive : ∀ t : Tags σ, 0 < q t.val)
    (kraft : ∑ t : Tags σ, q t.val ≤ 1) :
    labelCost p σ ≤ ∑ i, p.weight i * bits (q (σ i)) := by
  have le := gibbs_row univ (fun t _ => (pos p σ t).le) (total p σ)
    (fun t _ => (positive t).le) kraft (fun t _ _ => positive t)
  rw [←by_tag p σ (fun t => bits (q t))]
  simpa only [show bits 1 = 0 by simp [bits],sub_zero] using le

end CutOverlaps.Dictionary.Split
