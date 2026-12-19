import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! An open witness with a fixed gap is contained in a union of whole
cells once the coding images of the cells have small uniform diameter.
Positive measure is preserved while replacing the witness by a set
determined by finitely many symbolic coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformCylinderWitness
open Set Finset Metric MeasureTheory
open scoped ENNReal

universe u

variable {P X Ω : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X] [MeasurableSpace Ω]

theorem conditioned_uniform_variation (K : Set P) (L : Set X)
    (hK : IsCompact K) (hL : IsCompact L) (F : P×X→ℝ) (hF : Continuous F)
    {t : ℝ} (ht : 0<t) :
    ∃ δ : ℝ,0<δ ∧ ∀ a∈K,∀ x∈L,∀ y∈L,dist x y<δ → |F (a,x)-F (a,y)|<t := by
  have hUC := (hK.prod hL).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,H⟩ := (Metric.uniformContinuousOn_iff.mp hUC) t ht
  refine ⟨δ,hδ,fun a ha x hx y hy hxy=>?_⟩
  exact H (a,x) ⟨ha,hx⟩ (a,y) ⟨ha,hy⟩ (by simpa [Prod.dist_eq,max_lt_iff,hδ] using hxy)

theorem good_cylinder_enlargement (μ : Measure Ω) (K : Set P) (L : Set X)
    (hK : IsCompact K) (hL : IsCompact L) (F : P×X→ℝ) (hF : Continuous F)
    (code : Ω→X) (hCode : ∀ x,code x∈L) {t : ℝ} (ht : 0<t)
    {p : ℝ≥0∞} (hp : ∀ a∈K,p≤μ {x | 2*t < |F (a,code x)|}) :
    ∃ δ : ℝ,0<δ ∧ ∀ {J : Type u} (cells : Finset J) (C : J→Set Ω),
      (∀ x,∃ j∈cells,x∈C j) →
      (∀ j∈cells,∀ x∈C j,∀ y∈C j,dist (code x) (code y)<δ) →
      ∀ a∈K,∃ good : Finset J,good⊆cells ∧
        p≤μ (⋃ j∈good,C j) ∧ (⋃ j∈good,C j)⊆{x | t < |F (a,code x)|} := by
  classical
  obtain ⟨δ,hδ,H⟩ := conditioned_uniform_variation K L hK hL F hF ht
  refine ⟨δ,hδ,fun {J} cells C hCover hSmall a ha=>?_⟩
  let good := cells.filter (fun j=>∃ x∈C j,2*t < |F (a,code x)|)
  refine ⟨good,Finset.filter_subset _ _,(hp a ha).trans (measure_mono ?_),?_⟩
  · intro x hx
    obtain ⟨j,hj,hxj⟩ := hCover x
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hj,⟨x,hxj,hx⟩⟩,hxj⟩⟩
  · intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    obtain ⟨hjg,hyj⟩ := mem_iUnion.mp hj
    obtain ⟨hjc,x,hxj,hx⟩ := Finset.mem_filter.mp hjg
    have hDiff := H a ha (code x) (hCode x) (code y) (hCode y) (hSmall j hjc x hxj y hyj)
    have hA : |F (a,code x)| ≤ |F (a,code x)-F (a,code y)|+|F (a,code y)| := by
      have E : F (a,code x)=F (a,code x)-F (a,code y)+F (a,code y) := by ring
      nth_rw 1 [E]
      exact abs_add_le _ _
    exact show t < |F (a,code y)| by linarith only [hA,hDiff,(show 2*t < |F (a,code x)| from hx)]


end MultiplicativeConvolutions.UniformCylinderWitness
