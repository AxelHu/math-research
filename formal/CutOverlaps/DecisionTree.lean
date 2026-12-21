import CutOverlaps.SplitInformation

/-! Charging a finite decision tree. The entropy of the target
itself is bounded directly, so leaves of equal target need not
be assigned different labels. Tests may vary from node to node. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Decision
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V O : Cells Ω} {A D : Set Ω} {β δ : ℝ}

def Solved (μ : Measure Ω) (V : Cells Ω) (D : Set Ω) :=
  ∀ᵐ x ∂μ, x ∈ D → ∀ᵐ y ∂μ, y ∈ D → y ∈ V.atPoint x

inductive Tree (μ : Measure Ω) (U V O : Cells Ω) (β δ : ℝ) : Set Ω → Prop
  | leaf {D} (solved : Solved μ V D) : Tree μ U V O β δ D
  | fork {D A} (mA : MeasurableSet A) (known : U.refines (flag A mA))
      (tested : Test μ O β δ D A)
      (left : Tree μ U V O β δ (D ∩ A))
      (right : Tree μ U V O β δ (D ∩ Aᶜ)) : Tree μ U V O β δ D

theorem Solved.zero (s : Solved μ V D) (mD : MeasurableSet D) :
    entropy μ D V (blank Ω) = 0 := by
  have eq : score μ D V (blank Ω) =ᵐ[μ.restrict D] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_mem mD,ae_restrict_of_ae s] with x hx solved
    have same : (D ∩ V.atPoint x : Set Ω) =ᵐ[μ] D := by
      filter_upwards [solved hx] with y hy
      exact propext ⟨fun h => h.1,fun h => ⟨h,hy h⟩⟩
    simp only [score,pointCost,pair,blank_at,univ_inter,inter_univ,
      measureReal_def,measure_congr same,sub_self]
  rw [entropy,integral_congr_ae eq,integral_zero]

variable [IsFiniteMeasure μ]

theorem Tree.bound (tree : Tree μ U V O β δ D) (mD : MeasurableSet D)
    (hd : 0 < δ) (hb : 0 < β) (scale : 48 ≤ β*bits δ) :
    entropy μ D V (blank Ω) ≤
      24/β * (entropy μ D O (blank Ω) - entropy μ D O U) := by
  induction tree with
  | leaf solved =>
    rw [solved.zero mD]
    have h : U.refines (blank Ω) := fun x => by rw [blank_at]; exact subset_univ _
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (entropy_mono μ mD O h))
  | @fork D A mA known tested _ _ left right =>
    have a := tested.decision mD mA hd hb scale
    have c := balance μ D (flag A mA) (blank Ω) V
    rw [pair_unit,pair_unit] at c
    have d := entropy_nonneg μ mD (flag A mA) V
    have eq (X : Cells Ω) : entropy μ D X (flag A mA) =
        entropy μ (D ∩ A) X (blank Ω) + entropy μ (D ∩ Aᶜ) X (blank Ω) := by
      rw [←flag_on μ mD mA,pair_unit]
    have seen := flag_on μ mD mA O U
    rw [absorbed known] at seen
    rw [eq V] at c
    rw [eq O] at a
    rw [seen]
    linarith only [a,c,d,left (mD.inter mA),right (mD.inter mA.compl)]

end CutOverlaps.Decision
