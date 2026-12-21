import CutOverlaps.CutOnce

/-! Entropy of the tuple of values under the product
measure. All fibers consist of actual atom indices and
may have cardinality greater than one. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {K : Type*} {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K))

theorem tuple_mass (x : Samples p) :
    (copies p).real ((label (tuple p)).atPoint x) = ∏ i, (p i).fiber (x i) := by
  have eq : (label (tuple p)).atPoint x =
      Set.pi univ (fun i => {z | (p i).value z = (p i).value (x i)}) := by
    ext y
    change (tuple p y = tuple p x) ↔ ∀ i ∈ univ, (p i).value (y i) = (p i).value (x i)
    exact ⟨fun h i _ => congrFun h i,fun h => funext fun i => h i (mem_univ _)⟩
  rw [eq,copies,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem tuple_bits (x : Samples p) :
    score (copies p) univ (label (tuple p)) (blank _) x =
      ∑ i, bits ((p i).fiber (x i)) := by
  simp only [score,pointCost,pair_unit,blank_at,univ_inter,tuple_mass,probReal_univ,
    show bits 1 = 0 by simp [bits],sub_zero]
  unfold bits
  rw [Real.log_prod (fun i _ => ((p i).fiber_positive (x i)).ne'),
    ←Finset.sum_neg_distrib,Finset.sum_div]

theorem member_entropy (i : Fin m) :
    (∫ x, bits ((p i).fiber (x i)) ∂copies p) = (p i).information := by
  have push : MeasurePreserving (fun x : Samples p => x i) (copies p) (p i).mass :=
    measurePreserving_eval (fun j => (p j).mass) i
  let g (a : Fin (p i).size) := bits ((p i).fiber a)
  have h : (∫ j, g j ∂(copies p).map (fun x => x i)) = ∫ x, g (x i) ∂copies p :=
    integral_map push.measurable.aemeasurable (Integrable.of_finite (f := g)).aestronglyMeasurable
  rw [push.map_eq,(p i).integrate] at h
  exact h.symm.trans (p i).formula.symm

theorem table_entropy : price (copies p) (tuple p) = ∑ i, (p i).information := by
  rw [price,entropy,setIntegral_univ]
  simp_rw [tuple_bits]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun i _ => member_entropy p i

end CutOverlaps.Dictionary.Narrow
