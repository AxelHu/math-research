import CutOverlaps.SchedulePrices

/-! Allocate one common tolerance to each of the finitely many
physical grids. Only the single-copy cost has a multiplicity r. -/
noncomputable section
open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (a : Pace (Fintype.card K))
    (P : Measure (Samples p)) [IsProbabilityMeasure P] (T : ℕ)

def feeFactor := 2+(Real.exp 1-1)

theorem feeFactor_pos : 0 < feeFactor :=
  add_pos_of_pos_of_nonneg (by norm_num) Predict.slope_nn

theorem allocate_one {γ L₁ C V τ : ℝ}
    (e g : ℕ → Samples p → ℝ)
    (size : 0 ≤ V)
    (fit : L₁*a.fixed + γ*a.k*a.q + a.r*C ≤ τ*a.weight*a.q)
    (time : (T:ℝ) ≤ L₁*V)
    (first : buffer m a.span ≤ τ*V)
    (change : a.span*excess p P ≤ τ*V)
    (proj : w.invoice p a P T e ≤ γ*a.k*a.q*V)
    (gain : w.invoice p a P T g ≤ C*V) :
    w.allocation p a P T e g ≤ feeFactor*τ*V := by
  have den := mul_pos a.positive (show (0:ℝ) < a.q from Nat.cast_pos.mpr a.blocks)
  have pay : T*a.fixed + w.invoice p a P T e + a.r*w.invoice p a P T g ≤
      τ*V*(a.weight*a.q) := by
    linarith only [mul_le_mul_of_nonneg_right time a.fixed_nn,proj,
      mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg a.r),mul_le_mul_of_nonneg_right fit size]
  have z := (div_le_iff₀ den).mpr pay
  have bill := mul_le_mul_of_nonneg_left z Predict.slope_nn
  rw [←mul_div_assoc,Predict.slope] at bill
  unfold allocation feeFactor
  linarith only [first,change,bill]

end CutOverlaps.Dictionary.Frames

open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Layout Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)

variable [Nonempty K]

theorem schedule_count (b : Frames.Pace (Fintype.card K)) {γ τ C : ℝ}
    (cost : timeFactor r*b.fixed + γ*b.k*b.q + b.r*C ≤ τ*b.weight*b.q)
    {n m : ℕ} (pn : 0 < n) (pm : 0 < m) (u : Draws.Space n m)
    (first : Frames.buffer (6*m) b.span ≤ τ*(m*(n:ℝ)))
    (change : let a := Divide.layout u pm
              b.span*Frames.excess (a.laws hp) (a.joint hp) ≤ τ*(m*(n:ℝ)))
    (proj : ∀ θ : K → Fin 3, projectionBill hp r c θ b pm u ≤ γ*b.k*b.q*(m*(n:ℝ)))
    (gain : ∀ θ : K → Fin 3, invoiced hp r c θ b pm u ≤ C*(m*(n:ℝ))) :
    absoluteCount hp r c b.η pm u ≤ Frames.shifts K*(Frames.feeFactor*τ)*(m*(n:ℝ)) := by
  let a := Divide.layout u pm
  let w := a.frames s c
  let q := a.laws hp
  let P := a.joint hp
  let T := r.horizon (8*n*m)
  refine (a.both_costs s c q b P (a.marginal hp) T).trans ?_
  have bound (θ : K → Fin 3) := w.allocate_one q b P T
    (a.errorAt s c q θ b) (a.gain s c q θ b.span) (by positivity)
    cost (schedule_time r pn pm) first change (proj θ) (gain θ)
  refine (sum_le_sum (s := univ) fun θ _ => bound θ).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Frames.shifts]
  ring

end CutOverlaps.Dictionary
