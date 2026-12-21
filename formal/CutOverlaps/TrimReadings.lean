import CutOverlaps.GridPoint
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-! Any finite point reading can be decoded exactly at a fixed
metric resolution on a set of arbitrarily large measure. -/

noncomputable section
open Set MeasureTheory Metric
namespace CutOverlaps.Cells

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ}

theorem trim_set {U : Set X} (hU : MeasurableSet U) (pos : 0 < ε) :
    ∃ K ⊆ U, IsCompact K ∧ μ.real (U \ K) ≤ ε := by
  obtain ⟨K,sub,compact,small⟩ := hU.exists_isCompact_diff_lt (μ := μ)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr pos).ne'
  refine ⟨K,sub,compact,?_⟩
  have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top small.le
  rwa [ENNReal.toReal_ofReal pos.le] at q

theorem trim_flag {U : Set X} (hU : MeasurableSet U) (pos : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧ μ.real Bᶜ ≤ ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y < r → x ∈ U → y ∈ U := by
  obtain ⟨P,subP,cp,smallP⟩ := trim_set μ hU (half_pos pos)
  obtain ⟨Q,subQ,cq,smallQ⟩ := trim_set μ hU.compl (half_pos pos)
  have disj : P ⊆ Qᶜ := fun _ hp hq => subQ hq (subP hp)
  obtain ⟨r,hr,sep⟩ := cp.exists_thickening_subset_open cq.isClosed.isOpen_compl disj
  refine ⟨P ∪ Q,(cp.union cq).measurableSet,?_,r,hr,?_⟩
  · have covered : (P ∪ Q)ᶜ ⊆ (U \ P) ∪ (Uᶜ \ Q) := by
      intro x hx
      by_cases h : x ∈ U
      · exact Or.inl ⟨h,fun hit => hx (Or.inl hit)⟩
      exact Or.inr ⟨h,fun hit => hx (Or.inr hit)⟩
    exact (measureReal_mono covered).trans
      ((measureReal_union_le _ _).trans ((add_le_add smallP smallQ).trans_eq (add_halves _)))
  intro x hx y hy near hit
  have mem : x ∈ P := hx.resolve_right fun h => subQ h hit
  have out : y ∈ Qᶜ := sep (mem_thickening_iff.mpr ⟨x,mem,by rwa [dist_comm]⟩)
  exact subP (hy.resolve_right out)

theorem trim_finite (S : Finset (Set X)) (meas : ∀ U ∈ S, MeasurableSet U)
    (pos : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧ μ.real Bᶜ ≤ ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y < r → ∀ U ∈ S, x ∈ U → y ∈ U := by
  classical
  induction S using Finset.induction_on generalizing ε with
  | empty => exact ⟨univ,MeasurableSet.univ,by simpa using pos.le,1,one_pos,by simp⟩
  | @insert U S _ ih =>
    obtain ⟨B,mB,b,r,hr,all⟩ :=
      ih (fun V h => meas V (Finset.mem_insert_of_mem h)) (half_pos pos)
    obtain ⟨C,mC,c,t,ht,one⟩ := trim_flag μ (meas U (Finset.mem_insert_self _ _)) (half_pos pos)
    refine ⟨B ∩ C,mB.inter mC,?_,min r t,lt_min hr ht,?_⟩
    · rw [compl_inter]
      exact (measureReal_union_le _ _).trans ((add_le_add b c).trans_eq (add_halves _))
    intro x hx y hy near V hv hit
    rcases Finset.mem_insert.mp hv with rfl | hs
    · exact one x hx.2 y hy.2 (lt_min_iff.mp near).2 hit
    exact all x hx.1 y hy.1 (lt_min_iff.mp near).1 V hs hit

theorem trim_reading (R : Cells X) (pos : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧ μ.real Bᶜ ≤ ε ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y < r → y ∈ R.atPoint x := by
  classical
  obtain ⟨B,mB,price,r,hr,all⟩ := trim_finite μ R.parts (fun _ h => R.part_meas h) pos
  refine ⟨B,mB,price,r,hr,fun x hx y hy near => ?_⟩
  exact all x hx y hy near (R.atPoint x)
    (R.finite.mem_toFinset.mpr (mem_range_self x)) (R.mem x)

end CutOverlaps.Cells
