import CutOverlaps.NarrowBox

/-! Two successive cuts halve a coordinate width.
Both choice intervals have length exactly one third
of the original width. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : Cells Ω) {Y : Cells Ω}
    {P : Set Ω → Prop} {f : I → Ω → ℝ} {r : ℝ} {F : Bill Ω}
    (stable : Stable P f) (cuts : Cuts μ Y P f r F)

include stable cuts

theorem trim (K : Bill Ω) {C : Set Ω} (ok : P C) (box : fits f r C) (i : I)
    {u v : ℝ} (side : thin (f i) u C) (room : u-v+r/3 ≤ v)
    (done : ∀ Z ⊆ C, P Z → thin (f i) v Z → entropy μ Z X Y ≤ K Z) :
    entropy μ C X Y ≤ K C + F C := by
  obtain ⟨a,h⟩ := side
  obtain ⟨t,⟨lo,hi⟩,fee⟩ := cuts C ok box i (a+u-v)
  obtain ⟨good,bad⟩ := stable C ok i t
  refine join μ X Y (K := K) fee (done _ inter_subset_left good ?_)
    (done _ inter_subset_left bad ?_)
  · refine ⟨a,fun x hx => ⟨(h x hx.1).1,?_⟩⟩
    exact (show f i x ≤ t from hx.2).trans (by linarith only [room,hi])
  refine ⟨a+u-v,fun x hx => ⟨lo.trans (le_of_not_ge hx.2),?_⟩⟩
  exact (h x hx.1).2.trans_eq (by ring)

theorem halve (K : Bill Ω) {C : Set Ω} (ok : P C) (box : fits f r C) (i : I)
    (done : ∀ Z ⊆ C, P Z → thin (f i) (r/2) Z → entropy μ Z X Y ≤ K Z) :
    entropy μ C X Y ≤ K C + 2*F C := by
  rw [two_mul,←add_assoc]
  refine trim X stable cuts (K.plus F) ok box i (box i) (v := 2*r/3) (by linarith) ?_
  intro Z sub good side
  exact trim X stable cuts K good (box.mono sub) i side (v := r/2) (by linarith)
    (fun U h => done U (h.trans sub))

end CutOverlaps.Dictionary.Narrow
