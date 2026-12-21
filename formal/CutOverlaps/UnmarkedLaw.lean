import CutOverlaps.UnmarkedRow

/-! True conditional geometric input. The comparison is valid
for every nested refinement of the unmarked filtration. In particular
we can reveal the clock-crossing prefix before predicting to depth k.
Each direction remains fixed on the resulting conditional law. -/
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

variable (P : Measure (Samples q)) [IsProbabilityMeasure P]


structure RowFiltration where
  cells : ℕ → Cells (Samples q)
  earlier : ∀ i l, i ≤ l → (cells l).refines (cells i)
  reveals : ∀ i, (cells i).refines (a.openRow s c q θ j i)

def baseRow : a.RowFiltration s c q θ j where
  cells := a.openRow s c q θ j
  earlier _ _ e := open_nested e
  reveals _ _ _ h := h

variable (D : a.RowFiltration s c q θ j) (h : ℕ) (x : Samples q)

def openLaw := Kernel.sample P ((D.cells h).atPoint x)

def openPoint (i : Fin (a.openLaw s c q θ j P D h x).size) :=
  a.remPoint s c q θ j (a.localTime s c q j h x) ((a.openLaw s c q θ j P D h x).value i)

def activeRow := a.current s c q x k (a.localTime s c q j h x) j

def openLoss (α : ℝ) :=
  shortfall (a.openLaw s c q θ j P D h x).mass (a.openPoint s c q θ j P D h x) k δ α

def rowGap (α : ℝ) (u : ℕ) (z : Samples q) :=
  if a.activeRow s c q k j u z then a.openLoss s c q θ k δ j P D u z α else 0

def rowTarget (r : ℝ) (u : ℕ) (z : Samples q) := if a.activeRow s c q k j u z then r else 0

def projectedMean := History.selectMean P (a.marker s c q j) D.cells
  (a.testTrial s c q θ k δ j)

theorem trial_average (live : 0 < P.real ((D.cells h).atPoint x)) :
    a.projectedMean s c q θ k δ j P D h x =
      if a.activeRow s c q k j h x then
        ∫ i, a.offer s c q θ k δ j (a.marker s c q j x) (a.localTime s c q j h x) x
          (a.openPoint s c q θ j P D h x i) ∂(a.openLaw s c q θ j P D h x).mass else 0 := by
  let C := D.cells h
  let V := a.marker s c q j x
  let t := a.localTime s c q j h x
  let g y := a.offer s c q θ k δ j V t x (a.remPoint s c q θ j t y)
  have e : a.projectedMean s c q θ k δ j P D h x =
      Ledger.avg P C (fun y => if a.activeRow s c q k j h x then g y else 0) x := by
    refine Ledger.avg_equal P live ?_
    intro y h'
    have hy := D.reveals h x h'
    change a.testTrial s c q θ k δ j V h y = _
    rw [testTrial,show a.validTrial s c q k j V h y = a.activeRow s c q k j h x by
      rw [validTrial,open_time hy,open_prefix hy,←validTrial]
      exact propext (a.trial_ok s c q k j h x)]
    rw [open_time hy,bidAgainst,a.offer_same s c q θ k δ j V _ x (open_field hy) (open_tag hy)]
  rw [e]
  split
  · exact Ledger.sample_eq P C g x
  exact Ledger.avg_fixed P C x 0

theorem lower_trial (α : ℝ)
    (live : 0 < P.real ((D.cells h).atPoint x)) :
    a.rowTarget s c q k j (α*k + 2*δ*k) h x ≤
      a.projectedMean s c q θ k δ j P D h x + a.rowGap s c q θ k δ j P D α h x + |discount K| := by
  rw [a.trial_average s c q θ k δ j P D h x live,rowTarget,rowGap]
  split
  · let d := a.openLaw s c q θ j P D h x
    let Y := a.openPoint s c q θ j P D h x
    let f := a.offer s c q θ k δ j (a.marker s c q j x) (a.localTime s c q j h x) x
    have e : depthValue d.mass Y k δ + 2*δ*k ≤ (∫ i, f (Y i) ∂d.mass) + discount K := by
      unfold f offer rowBid
      exact quote_lower _ _ _ _ d.mass Y (fun _ => piece_zero _ _ _)
    have b : α*k - depthValue d.mass Y k δ ≤ a.openLoss s c q θ k δ j P D h x α :=
      le_max_right _ _
    change _ ≤ (∫ i, f (Y i) ∂d.mass) + _ + _
    linarith only [b,e,le_abs_self (discount K)]
  simp

end CutOverlaps.Dictionary.Layout
