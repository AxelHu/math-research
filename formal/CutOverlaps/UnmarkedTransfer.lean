import CutOverlaps.UnmarkedLaw

/-! Pay one k-fold entropy of the actual multiplier to remove it from
every conditioning cell of a whole row. The clock mask stays inside
the test, so nothing is claimed conditional on that mask. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)
variable (j : Fin m)

variable (P : Measure (Samples q)) [IsProbabilityMeasure P] (α : ℝ)

def relativeScore := History.selectTest (a.marker s c q j) (a.testTrial s c q θ k δ j)

def sidePrice (K : Type*) [Fintype K] (k : ℕ) (δ : ℝ) :=
  (capScore K k δ)^2*k*Real.log 2

def levelSlack (K : Type*) [Fintype K] := |discount K|+1

theorem relative_bound (W : a.RowFiltration s c q θ j) (hk : 0 < k) (hd : 0 ≤ δ) (R : ℕ) :
    Ledger.total P R (a.rowTarget s c q k j (α*k + 2*δ*k)) ≤
      Ledger.total P R (a.relativeScore s c q θ k δ j) +
      Ledger.total P R (a.rowGap s c q θ k δ j P W α) +
      R*levelSlack K + sidePrice K k δ * price P (a.marker s c q j) := by
  let U := a.marker s c q j
  let g := a.testTrial s c q θ k δ j
  let D := W.cells
  let B := a.projectedMean s c q θ k δ j P W
  let G := a.rowGap s c q θ k δ j P W α
  let A := a.relativeScore s c q θ k δ j
  have e := History.hidden P U (D := D) (g := g) W.earlier hk
    (score_one k δ hd) (a.trial_range s c q θ k δ j hd) (fun v t x y h =>
      a.trial_adapted s c q θ k δ j v t x y (W.reveals _ x h)) R
  have b : Ledger.total P R B - Ledger.total P R A ≤
      R+(capScore K k δ)^2*(k*(Real.log 2 * price P U)) :=
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans e)
  have c' : Ledger.total P R (a.rowTarget s c q k j (α*k + 2*δ*k)) ≤
      Ledger.total P R (fun h x => B h x + G h x + |discount K|) := by
    refine sum_le_sum fun h _ => ?_
    apply integral_mono_ae Integrable.of_finite Integrable.of_finite
    filter_upwards [Kernel.live (D h) P] with x hx
    exact a.lower_trial s c q θ k δ j P W h x α hx
  rw [Ledger.add,Ledger.add,Ledger.fixed] at c'
  change _ ≤ Ledger.total P R A + Ledger.total P R G + R*levelSlack K + sidePrice K k δ * price P U
  unfold sidePrice levelSlack
  linarith only [b,c']

end CutOverlaps.Dictionary.Layout
