import CutOverlaps.ShortLists
import CutOverlaps.Flags

/-! Use a short list only on a measurable event. Outside the
event the auxiliary conditioning partition reveals the answer.
This does not change entropy localized to the event. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω] {X Y : Cells Ω}
    {q : ℕ} {B : Set Ω} (μ : Measure Ω) [IsFiniteMeasure μ]

theorem price_on (mB : MeasurableSet B) (hq : 0 < q)
    (lists : ∀ x ∈ B, ∃ t : Finset (Set Ω), t.card ≤ q ∧
      ∀ y ∈ Y.atPoint x, X.atPoint y ∈ t) :
    entropy μ B X Y ≤ μ.real B * bits (1/q) := by
  let z : Ω := Classical.arbitrary Ω
  let f (x : Ω) := if x ∈ B then z else x
  have mf : Measurable f := measurable_const.piecewise mB measurable_id
  let R := (Y.pair (flag B mB)).pair (X.pull f mf)
  have cover : Lists X R q := by
    intro x
    by_cases h : x ∈ B
    · obtain ⟨t,bound,all⟩ := lists x h
      exact ⟨t,bound,fun y hy => all y hy.1.1⟩
    refine ⟨{X.atPoint x},by simpa using hq,?_⟩
    intro y hy
    have out : y ∉ B := by simpa [flag,h] using hy.1.2
    have eq : f y ∈ X.atPoint (f x) := hy.2
    simp only [f,h,out,if_false] at eq
    exact Finset.mem_singleton.mpr (X.stable eq)
  have same : entropy μ B X Y = entropy μ B X R := by
    unfold entropy
    refine setIntegral_congr_fun mB fun x hx => ?_
    have cells : B ∩ R.atPoint x = B ∩ Y.atPoint x := by
      ext y
      constructor
      · exact fun h => ⟨h.1,h.2.1.1⟩
      rintro ⟨hy,hit⟩
      refine ⟨hy,⟨hit,?_⟩,?_⟩
      · simpa [flag,hx] using hy
      change f y ∈ X.atPoint (f x)
      simpa [f,hy,hx] using X.mem z
    simp only [score,pointCost,pair,←inter_assoc,cells]
  exact same.le.trans (cover.price μ hq mB)

end CutOverlaps.Cells
