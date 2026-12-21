import CutOverlaps.RelativeTotal

/-! Cancellation of the selected-direction score over the entire
layout. The only lower entropy quantity left is the simultaneously
tested shortfall on genuine conditional laws. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)

variable (P : Measure (Samples q)) [IsProbabilityMeasure P] (α : ℝ)
    (W : ∀ j, a.RowFiltration s c q θ j)


def geometricBill := ∑ j, Ledger.total P (r.horizon (a.len j))
  (a.rowGap s c q θ k δ j P (W j) α)

variable (s) in
def sideEntropy := ∑ j, price P (a.marker s c q j)

variable (s) in
def validStarts := ∫ x, (∑ j, (a.validLength s c q k j x:ℝ)) ∂P

theorem projected_total (hk : 0 < k) (hd : 0 ≤ δ) :
    (α*k + 2*δ*k)*a.validStarts s c q k P ≤
      Ledger.total P (r.horizon N) (a.scoreAt s c q θ k δ) +
      a.geometricBill r c q θ k δ P α W +
      (r.hi*N+m)*levelSlack K + sidePrice K k δ * a.sideEntropy s c q P := by
  have e := sum_le_sum (s := univ) (fun j _ =>
    a.relative_bound s c q θ k δ j P α (W j) hk hd (r.horizon (a.len j)))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum,
    ←a.score_total,←a.target_total,a.permit_total] at e
  have nn : 0 ≤ levelSlack K := by unfold levelSlack; positivity
  exact e.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (a.row_sum_room r) nn)) le_rfl)

theorem stage_budget (law : Predict.marginals q P) (hk : 0 < k) (hd : 0 ≤ δ) :
    Ledger.total P (r.horizon N) (a.stage s c q θ k δ) + (α*k)*a.validStarts s c q k P ≤
      Ledger.total P (r.horizon N) (fun t x =>
        if (a.frames s c).interior q k t x then a.outlay s c q θ k t x else 0) +
      a.geometricBill r c q θ k δ P α W +
      (r.hi*N+m)*levelSlack K + sidePrice K k δ * a.sideEntropy s c q P +
      r.horizon N*quoteSlack K + (capScore K k δ)^2*(k*Frames.excess q P) := by
  have e := a.quote_budget s c q θ k δ P law hk hd (r.horizon N)
  rw [a.permit_total] at e
  have b := a.projected_total r c q θ k δ P α W hk hd
  unfold validStarts at b ⊢
  linarith only [b,e]

end CutOverlaps.Dictionary.Layout
