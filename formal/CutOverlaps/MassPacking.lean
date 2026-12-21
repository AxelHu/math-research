import CutOverlaps.ExactRate
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A disjoint family of balls of uniformly positive mass has
bounded cardinality. A maximal such family covers the candidate
centers on doubling its radii. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Classical
namespace CutOverlaps.Ball

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} {r b : ℝ}

def packing (E : Set X) (r : ℝ) :=
  {t : Finset X | (↑t : Set X) ⊆ E ∧
    (↑t : Set X).PairwiseDisjoint (fun x => Metric.ball x r)}

theorem packing_price {t : Finset X} (h : t ∈ packing E r) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    ∑ x ∈ t, μ.real (Metric.ball x r) ≤ 1 := by
  rw [←measureReal_biUnion_finset h.2 (fun _ _ => Metric.isOpen_ball.measurableSet)]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem packing_bound {t : Finset X} (h : t ∈ packing E r) (pb : 0 < b)
    (cost : ∀ x ∈ E, b ≤ μ.real (Metric.ball x r)) :
    t.card ≤ ⌊1/b⌋₊ := by
  have le : ∑ _ ∈ t, b ≤ 1 :=
    (Finset.sum_le_sum fun x hx => cost x (h.1 hx)).trans (packing_price h μ)
  rw [Finset.sum_const,nsmul_eq_mul] at le
  exact Nat.le_floor ((le_div_iff₀ pb).mpr le)

theorem packing_cover (pr : 0 < r) (pb : 0 < b)
    (cost : ∀ x ∈ E, b ≤ μ.real (Metric.ball x r)) :
    ∃ t ∈ packing E r, E ⊆ ⋃ x ∈ t, Metric.ball x (2*r) := by
  have finite : (Finset.card '' packing E r).Finite := by
    apply (finite_Iic ⌊1/b⌋₊).subset
    rintro _ ⟨t,ht,rfl⟩
    exact packing_bound ht pb cost
  have nil : (packing E r).Nonempty := ⟨∅,by simp [packing]⟩
  obtain ⟨t,ht,maximal⟩ := finite.exists_maximalFor' _ _ nil
  refine ⟨t,ht,?_⟩
  intro x hx
  by_contra miss
  have far (y : X) (hy : y ∈ t) : 2*r ≤ dist x y :=
    le_of_not_gt fun hit => miss (mem_iUnion₂.mpr ⟨y,hy,Metric.mem_ball.mpr hit⟩)
  have fresh : x ∉ t := by
    intro hit
    have h := far x hit
    rw [dist_self] at h
    linarith only [h,pr]
  have valid : insert x t ∈ packing E r := by
    simp only [packing,mem_setOf_eq,Finset.coe_insert]
    refine ⟨insert_subset hx ht.1,ht.2.insert_of_notMem fresh ?_⟩
    intro y hy
    apply disjoint_left.mpr
    intro z zx zy
    have h := Metric.mem_ball.mp zx
    rw [dist_comm] at h
    exact (not_lt_of_ge (far y hy))
      ((dist_triangle x z y).trans_lt (by linarith only [h,Metric.mem_ball.mp zy]))
  have contradict := maximal valid (Finset.card_le_card (Finset.subset_insert x t))
  rw [Finset.card_insert_of_notMem fresh] at contradict
  omega

end CutOverlaps.Ball
