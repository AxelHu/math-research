import CutOverlaps.PaymentTotal
import CutOverlaps.AbsoluteClocks

/-! A finite single-copy bound on the actual spelling experiment.
Only the first two coefficients contribute to the leading constant.
No assumption on orthogonal entropy or image dimension is used. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


variable (θ : K → Fin 3) (D : ℕ) (P : Measure (Samples q)) [IsProbabilityMeasure P] (T : ℕ)

def singleGain := Ledger.total P T (fun t x =>
  if (a.frames s c).interior q D t x then a.gain s c q θ D t x else 0)

omit [IsProbabilityMeasure P] in
theorem invoice_gain (b : Frames.Pace (Fintype.card K)) (eq : b.span = D) :
    (a.frames s c).invoice q b P T (a.gain s c q θ D) =
      a.singleGain s c q θ D P T := by
  subst D
  rfl

theorem single_split :
    a.singleGain s c q θ D P T =
      Ledger.total P T (fun t x =>
        if (a.frames s c).interior q D t x then a.outlay s c q θ D t x else 0) -
      Ledger.total P T (a.rebate s c q θ D) := by
  rw [singleGain,←Ledger.sub]
  apply congrArg (Ledger.total P T)
  funext t x
  by_cases h : (a.frames s c).interior q D t x
  · simp only [if_pos h,gain]
  have e : ∀ j, ¬ a.current s c q x D t j := fun j b => h b.interior
  simp only [if_neg h,rebate,e,if_false,sum_const_zero,sub_zero]

def startRate (K : Type*) [Fintype K] := Window.fixed K + 4 + Tariff.dim K

def movementRate (K : Type*) [Fintype K] := 20*Tariff.dim K * extent K

def dependenceRate (K : Type*) [Fintype K] (D : ℕ) :=
  D + 3*(Tariff.limit K D)^2*D*Real.log 2

def cutPrice (K : Type*) [Fintype K] (D : ℕ) :=
  opening K D + D*Natural.fee K (Natural.width K)

theorem actual_room (r : ClockRange s) (x : Samples q) :
    a.tickAt s c q m x ≤ r.horizon N :=
  a.room r (fun j => Rectangle.value q j x)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)

theorem single_bound (norm : normalized s c) (pos : 0 < D)
    (room : ∀ x, a.tickAt s c (a.laws hp) m x ≤ T) :
    a.singleGain s c (a.laws hp) θ D (a.joint hp) T ≤
      startRate K*T + movementRate K*Frames.separate (a.laws hp) +
      D*(Natural.conditioned s c p N - ∑ j, Natural.conditioned s c p (a.len j)) +
      dependenceRate K D*(Frames.separate (a.laws hp) - price (a.joint hp) id) +
      m*cutPrice K D := by
  have h := a.end_ledger s c θ D hp norm T pos
  have l := a.paid_rows s c (a.laws hp) θ D T (a.joint hp) norm room (a.marginal hp) pos
  have e := mul_le_mul_of_nonneg_left (a.spelling_budget s c θ hp)
    (by positivity : (0:ℝ) ≤ D)
  rw [single_split]
  unfold Window.risk Frames.excess at h l
  unfold startRate movementRate dependenceRate cutPrice
  linarith only [h,l,e]

end CutOverlaps.Dictionary.Layout
