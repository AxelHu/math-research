import CutOverlaps.CutProducts

/-! The sum reveals every scalar sum of a selected
coordinate and the matching remaining coordinates. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Narrow

variable {K : Type*} [Fintype K] {m : ℕ}
    (p : Fin m → Law (EuclideanSpace ℝ K))

theorem total_read (i : Fin m) (k : K) (x : Samples p) :
    aggregate p x k = component p i k x + rest p i k x := by
  have line : aggregate p x k = ∑ j, component p j k x :=
    map_sum (EuclideanSpace.projₗ k : EuclideanSpace ℝ K →ₗ[ℝ] ℝ)
      (fun j => (p j).value (x j)) univ
  exact line.trans (add_sum_erase _ (fun j => component p j k x) (mem_univ i)).symm

theorem reads (i : Fin m) (k : K) : (label (aggregate p)).refines
    (label fun x => component p i k x + rest p i k x) := by
  intro x y h
  change aggregate p y = aggregate p x at h
  change component p i k y + rest p i k y = component p i k x + rest p i k x
  rw [←total_read,←total_read,h]

theorem unit (bounded : ∀ i, Dyadic.supported (Dyadic.ball K) (p i)) :
    fits (coordinate p) 2 Set.univ := by
  rintro ⟨i,k⟩
  refine ⟨-1,fun x _ => ?_⟩
  have h := (PiLp.dist_apply_le ((p i).value (x i)) 0 k).trans
    (Metric.mem_closedBall.mp (bounded i (x i)))
  change dist (component p i k x) 0 ≤ 1 at h
  rw [Real.dist_eq,sub_zero] at h
  exact ⟨(abs_le.mp h).1,(abs_le.mp h).2.trans (by norm_num)⟩

end CutOverlaps.Dictionary.Narrow
