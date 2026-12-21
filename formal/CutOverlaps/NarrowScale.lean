import CutOverlaps.NarrowPass

/-! Backward induction over a finite succession of
halvings. The total bound at a node uses the event costs
evaluated on that same node, before any additional cuts. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow
open Cells

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Cells Ω}
    {P : Set Ω → Prop} {f : I → Ω → ℝ} {s : ℕ → ℝ} {F : ℕ → Bill Ω}

omit [MeasurableSingletonClass Ω] [Finite Ω] [IsFiniteMeasure μ] in
theorem levels (next : ∀ n, s (n+1) = s n/2)
    (step : ∀ n, Round μ X Y P f (s n) (F n))
    (n : ℕ) (K : Bill Ω) (last : ∀ Z, P Z → fits f (s n) Z → entropy μ Z X Y ≤ K Z)
    (C : Set Ω) (ok : P C) (box : fits f (s 0) C) :
    entropy μ C X Y ≤ K C + Fintype.card I * ∑ h ∈ Finset.range n, F h C := by
  induction n generalizing K with
  | zero => simpa using last C ok box
  | succ n ih =>
    let B := (F n).times (Fintype.card I) (by positivity)
    have bound : ∀ Z, P Z → fits f (s n) Z → entropy μ Z X Y ≤ K.plus B Z := by
      intro Z good small
      apply full (step n) K good small
      intro U _ hu fine
      rw [←next] at fine
      exact last _ hu fine
    rw [Finset.sum_range_succ]
    refine (ih _ bound).trans_eq ?_
    change K C + Fintype.card I * F n C + _ = _
    ring

def size (h : ℕ) := Phase.period h / 4

theorem next_size (n : ℕ) : size (n+1) = size n/2 := by
  unfold size
  linarith only [Phase.finer n]

theorem start_size : size 0 = 1/4 := by
  rw [size,Phase.period,Components.tolerance_nat,pow_zero]

theorem refine_all (stable : Stable P f) (cuts : ∀ n, Cuts μ Y P f (size n) (F n))
    (n : ℕ) (last : ∀ Z, P Z → fits f (size n) Z → entropy μ Z X Y = 0)
    (C : Set Ω) (ok : P C) (box : fits f (1/4) C) :
    entropy μ C X Y ≤ 2*Fintype.card I * ∑ h ∈ Finset.range n, F h C := by
  rw [←start_size] at box
  have h := levels next_size (fun j => steps X stable (cuts j)) n (Bill.empty Ω)
    (fun Z hz b => (last Z hz b).le) C ok box
  simp only [Bill.empty,Bill.times,zero_add,←Finset.mul_sum] at h
  exact h.trans_eq (by ring)

end CutOverlaps.Dictionary.Narrow
