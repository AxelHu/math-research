import CutOverlaps.Prediction
import CutOverlaps.Peak

/-! A decoder only needs its ordinary coarse-label predictor on
those conditioning cells where it declares an ambiguity. Both the
declaration and the exact decoding condition are local to B. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {B E : Set Ω} {X Y C : Cells Ω}

structure Decoder (B E : Set Ω) (X Y : Cells Ω) : Prop where
  readable : ∀ x ∈ B ∩ E, B ∩ Y.atPoint x ⊆ E
  decoded : ∀ x ∈ B \ E, B ∩ Y.atPoint x ⊆ X.atPoint x

def ambiguous (B : Set Ω) (X Y : Cells Ω) :=
  {x | ¬ B ∩ Y.atPoint x ⊆ X.atPoint x}

theorem own_decoder (B : Set Ω) (X Y : Cells Ω) :
    Decoder B (ambiguous B X Y) X Y := by
  constructor
  · intro x hx y hy h
    have e : B ∩ Y.atPoint y ⊆ X.atPoint y := h
    rw [Y.stable hy.2] at e
    have hxy : x ∈ X.atPoint y := e ⟨hx.1,Y.mem x⟩
    exact hx.2 (by rw [X.stable hxy]; exact e)
  · intro x hx
    exact not_not.mp hx.2

theorem ambiguous_measurable (B : Set Ω) (X Y : Cells Ω) :
    MeasurableSet (ambiguous B X Y) := by
  let f := fun z : Set Ω × Set Ω => ¬ B ∩ z.2 ⊆ z.1
  let t := (X.parts ×ˢ Y.parts).filter f
  have e : ambiguous B X Y = ⋃ z ∈ t, z.1 ∩ z.2 := by
    ext x
    constructor
    · intro h
      have pair : (X.atPoint x,Y.atPoint x) ∈ X.parts ×ˢ Y.parts :=
        Finset.mem_product.mpr ⟨X.finite.mem_toFinset.mpr (mem_range_self x),
          Y.finite.mem_toFinset.mpr (mem_range_self x)⟩
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨pair,h⟩,X.mem x,Y.mem x⟩
    · intro h
      obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
      obtain ⟨c,d⟩ := Finset.mem_product.mp a
      change ¬ B ∩ Y.atPoint x ⊆ X.atPoint x
      rw [X.eq_of_mem c hx.1,Y.eq_of_mem d hx.2]
      exact b
  rw [e]
  refine t.measurableSet_biUnion fun z hz => ?_
  obtain ⟨c,d⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  exact (X.part_meas c).inter (Y.part_meas d)

variable (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem decode (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : Decoder B E X Y) :
    entropy μ B X Y = entropy μ (B ∩ E) X Y := by
  unfold entropy
  rw [←setIntegral_indicator hE]
  refine setIntegral_congr_fun hB fun x hx => ?_
  by_cases hit : x ∈ E
  · rw [indicator_of_mem hit]
    have a := h.readable x ⟨hx,hit⟩
    have b : (B ∩ E) ∩ Y.atPoint x = B ∩ Y.atPoint x := by
      exact Set.ext fun y =>
        ⟨fun hy => ⟨hy.1.1,hy.2⟩,fun hy => ⟨⟨hy.1,a hy⟩,hy.2⟩⟩
    simp only [score,pointCost,pair,←inter_assoc,b]
  · rw [indicator_of_notMem hit]
    have a := h.decoded x ⟨hx,hit⟩
    simp only [score,pointCost,pair,←inter_assoc,inter_eq_left.mpr a,sub_self]

theorem ambiguity_prediction (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : Decoder B E X Y) (r : Y.refines C)
    (pos : ∀ x, 0 ≤ score μ univ X C x) :
    entropy μ B X Y ≤ ∫ x in E, score μ univ X C x ∂μ := by
  rw [decode μ hB hE h]
  refine (predict μ (hB.inter hE) MeasurableSet.univ (subset_univ _) X r).trans ?_
  exact setIntegral_mono_set (score_integrable μ univ X C).integrableOn
    (ae_of_all _ pos) (ae_of_all _ fun _ hx => hx.2)

end CutOverlaps.Cells
