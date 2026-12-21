import CutOverlaps.SignalStep

/-! Each conditional spelling refinement costs no more
information than was available at the starting report. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells Components

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X O R P : Cells Ω}
    {F : Ω → M} {r β t : ℝ} {m : ℕ}

theorem charge (μ : Measure Ω) [IsProbabilityMeasure μ] (h : P.refines R) (Y : Cells Ω) :
    entropy μ univ Y R ≤ entropy μ univ Y P + entropy μ univ P R := by
  have eq : R.pair P = P := (Cells.pair_comm _ _).trans (absorbed h)
  have blank_eq : R.pair (blank Ω) = R := (Cells.pair_comm _ _).trans (pair_unit _)
  have bound := observe_cost μ Y R (blank Ω) P
  rwa [eq,blank_eq] at bound

def fee (μ : Measure Ω) (X O R : Cells Ω) (m : ℕ) (β t : ℝ) :=
  t+2+((1+cmi μ X O R)/(β*t))*bits (1/m)

theorem fee_nonneg (pt : 0 < t) (pb : 0 < β) (pm : 0 < m) :
    0 ≤ fee μ X O R m β t := by
  have info := cmi_nonneg μ X O R
  have price := Grid.list_price_nonneg pm
  unfold fee
  positivity

theorem fee_mono (hx : X.refines P) (hp : P.refines R)
    (pt : 0 < t) (pb : 0 < β) (pm : 0 < m) :
    fee μ X O P m β t ≤ fee μ X O R m β t := by
  have eq : R.pair P = P := (Cells.pair_comm _ _).trans (absorbed hp)
  have info := cmi_given (Y := O) μ ((R.snd X).trans hx)
  rw [eq] at info
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (add_le_add le_rfl info) (mul_pos pb pt).le)
      (Grid.list_price_nonneg pm))

omit [IsProbabilityMeasure μ] in
theorem Tests.weaken (test : Tests μ X O R F r β t) {t' : ℝ} (le : t ≤ t') :
    Tests μ X O R F r β t' := by
  intro x
  obtain ⟨E,hE,read,hit,miss⟩ := test x
  exact ⟨E,hE,read,hit,fun y hy far =>
    (miss y hy far).trans (mul_le_mul_of_nonneg_right le measureReal_nonneg)⟩

end CutOverlaps.Signal
