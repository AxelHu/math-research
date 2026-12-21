import CutOverlaps.NarrowScale

/-! Three coarse halving rounds suffice for coordinates
in the unit ball. Each uses one midpoint bit per coordinate. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Cells Ω}
    {P : Set Ω → Prop} {f : I → Ω → ℝ} {F : ℕ → Bill Ω}

theorem midpoint (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Cells Ω)
    (stable : Stable P f) (r : ℝ) : Round μ X Y P f r (Bill.mass μ) := by
  intro K C ok box i last
  obtain ⟨a,h⟩ := box i
  obtain ⟨left,right⟩ := stable C ok i (a+r/2)
  refine join μ X Y (K := K) (cheap μ Y C {x | f i x ≤ a+r/2})
    (last _ inter_subset_left left ?_) (last _ inter_subset_left right ?_)
  · exact ⟨a,fun x hx => ⟨(h x hx.1).1,hx.2⟩⟩
  refine ⟨a+r/2,fun x hx => ⟨le_of_not_ge hx.2,?_⟩⟩
  exact (h x hx.1).2.trans_eq (by ring)

variable [Fintype I]

theorem initial (stable : Stable P f)
    (K : Bill Ω) (last : ∀ Z, P Z → fits f (1/4) Z → entropy μ Z X Y ≤ K Z)
    (ok : P univ) (box : fits f 2 univ) :
    entropy μ univ X Y ≤ K univ + 3*Fintype.card I*μ.real univ := by
  let s (j : ℕ) := 2*Phase.period j
  have next (n : ℕ) : s (n+1) = s n/2 := by
    unfold s
    linarith only [Phase.finer n]
  have first : s 0 = 2 := by simp [s,Phase.period,Components.tolerance_nat]
  have third : s 3 = 1/4 := by norm_num [s,Phase.period,Components.tolerance_nat]
  rw [←first] at box
  rw [←third] at last
  have le := levels next (fun n => midpoint μ X Y stable (s n)) 3 K last univ ok box
  refine le.trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change K univ + (Fintype.card I:ℝ) * (((3:ℕ):ℝ) * μ.real univ) = _
  push_cast
  ring

theorem account (stable : Stable P f) (cuts : ∀ n, Cuts μ Y P f (size n) (F n))
    (n : ℕ) (last : ∀ Z, P Z → fits f (size n) Z → entropy μ Z X Y = 0)
    (ok : P univ) (box : fits f 2 univ) :
    entropy μ univ X Y ≤ (2*Fintype.card I * ∑ h ∈ Finset.range n, F h univ) +
      3*Fintype.card I*μ.real univ := by
  let K := (Bill.family (Finset.range n) F).times (2*Fintype.card I) (by positivity)
  exact initial stable K (refine_all stable cuts n last) ok box

end CutOverlaps.Dictionary.Narrow
