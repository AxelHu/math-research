import CutOverlaps.Spill

/-! Retaining the comparison experiment. Every retained word
has a large section. At every retained word and continuation the
conditional test success loses at most β/2 by restriction. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Grid

variable {Ω : Type*} [MeasurableSpace Ω]

def trim (μ : Measure Ω) (W H : Cells Ω) (A G B : Set Ω) (β : ℝ) :=
  {x | x ∈ A ∧ x ∈ G ∧ x ∉ spill μ (W.pair H) B (β/2) ∧ x ∉ B}

structure Regular (μ : Measure Ω) (W H : Cells Ω) (A G B : Set Ω) (β : ℝ) : Prop where
  pos : 0 < β
  cap : β ≤ 1
  mA : MeasurableSet A
  mG : MeasurableSet G
  mB : MeasurableSet B
  fixedA : ∀ x ∈ A, W.atPoint x ⊆ A
  fixedG : ∀ x ∈ G, H.atPoint x ⊆ G
  good : ∀ x, μ.real (Gᶜ ∩ W.atPoint x) ≤ (1/4) * μ.real (W.atPoint x)
  tail : ∀ x ∈ A, μ.real (B ∩ W.atPoint x) ≤ (β/16) * μ.real (W.atPoint x)

namespace Regular

variable {μ : Measure Ω} {W H : Cells Ω} {A G B : Set Ω} {β : ℝ}
    (d : Regular μ W H A G B β)

include d in
theorem trim_measurable : MeasurableSet (trim μ W H A G B β) :=
  d.mA.inter (d.mG.inter ((spill_measurable _ _ _ _).compl.inter d.mB.compl))

variable [IsFiniteMeasure μ]

include d in
theorem word {x : Ω} (hx : x ∈ A) :
    μ.real (W.atPoint x) ≤ 2 * μ.real (trim μ W H A G B β ∩ W.atPoint x) := by
  let T := trim μ W H A G B β
  let U := W.atPoint x
  let Z := spill μ (W.pair H) B (β/2)
  have hp := d.pos
  have bad : μ.real (U ∩ Z) ≤ (1/8) * μ.real U := by
    apply le_of_mul_le_mul_left _ (show 0 < β/2 by positivity)
    exact (spill_price W H d.mB (by positivity) x).trans ((d.tail x hx).trans_eq (by ring))
  have small : μ.real (B ∩ U) ≤ 1/16 * μ.real U :=
    (d.tail x hx).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right d.cap (by norm_num)) measureReal_nonneg)
  have sub : U ⊆ T ∩ U ∪ (Gᶜ ∩ U ∪ (U ∩ Z ∪ B ∩ U)) := by
    intro y hy
    by_cases g : y ∈ G
    · by_cases z : y ∈ Z
      · exact Or.inr (Or.inr (Or.inl ⟨hy,z⟩))
      by_cases b : y ∈ B
      · exact Or.inr (Or.inr (Or.inr ⟨b,hy⟩))
      exact Or.inl ⟨⟨d.fixedA x hx hy,g,z,b⟩,hy⟩
    · exact Or.inr (Or.inl ⟨g,hy⟩)
  have bound : μ.real U ≤ μ.real (T ∩ U) +
      (1/4 * μ.real U + (1/8 * μ.real U + 1/16 * μ.real U)) := by
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ((measureReal_union_le _ _).trans
        (add_le_add (d.good x) ((measureReal_union_le _ _).trans (add_le_add bad small))))))
  change μ.real U ≤ 2 * μ.real (T ∩ U)
  linarith only [bound,show 0 ≤ μ.real U from measureReal_nonneg]

include d in
theorem pair {x : Ω} (hx : x ∈ trim μ W H A G B β) :
    (1-β/2) * μ.real ((W.pair H).atPoint x) ≤
      μ.real (trim μ W H A G B β ∩ (W.pair H).atPoint x) := by
  let U := (W.pair H).atPoint x
  let T := trim μ W H A G B β
  have low : μ.real (B ∩ U) ≤ β/2 * μ.real U := le_of_not_gt hx.2.2.1
  have sub : U ⊆ T ∩ U ∪ B ∩ U := by
    intro y hy
    by_cases e : y ∈ B
    · exact Or.inr ⟨e,hy⟩
    exact Or.inl ⟨⟨d.fixedA x hx.1 hy.1,d.fixedG x hx.2.1 hy.2,
      fun a => hx.2.2.1 ((spill_stable hy).mp a),e⟩,hy⟩
  have z : μ.real U ≤ μ.real (T ∩ U) + μ.real (B ∩ U) :=
    (measureReal_mono sub).trans (measureReal_union_le _ _)
  change (1-β/2) * μ.real U ≤ μ.real (T ∩ U)
  linarith only [low,z]

end Regular
end CutOverlaps.Grid
