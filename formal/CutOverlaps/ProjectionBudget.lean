import CutOverlaps.ProjectionRebate

/-! First global inequality for the absolute clock. It accounts for
all true starts, with one change of law to score the directional
predictors. The unconditioned entropy of the joint spelling never
appears with an uncancelled leading coefficient. -/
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


def quoteSlack (K : Type*) [Fintype K] := (Fintype.card K:ℝ) + |1+blur K| + 1

theorem quote_budget (P : Measure (Samples q)) [IsProbabilityMeasure P]
    (law : Predict.marginals q P) (hk : 0 < k) (hd : 0 ≤ δ) (T : ℕ) :
    Ledger.total P T (a.scoreAt s c q θ k δ) + Ledger.total P T (a.stage s c q θ k δ) ≤
      Ledger.total P T (fun t x =>
        if (a.frames s c).interior q k t x then a.outlay s c q θ k t x else 0) +
      Ledger.total P T (a.permit s c q k (2*δ*k)) +
      T*quoteSlack K + (capScore K k δ)^2*(k*Frames.excess q P) := by
  let w := a.frames s c
  let f := a.scoreAt s c q θ k δ
  let g := a.stage s c q θ k δ
  let h := fun t x => if w.interior q k t x then a.outlay s c q θ k t x else 0
  let r := a.permit s c q k (2*δ*k)
  let D := Fintype.card K + |1+blur K|
  let u := Ledger.mix (Narrow.copies q) (w.history q θ) f
  have cap : Ledger.total P T (fun t x => u t x + g t x) ≤
      Ledger.total P T (fun t x => h t x + r t x + D) := by
    apply Ledger.monotone
    intro t _ x
    have b : u t x + g t x ≤ a.rebate s c q θ k t x + r t x + |1+blur K| :=
      a.scoreAt_quote s c q θ k δ t x
    have e : a.rebate s c q θ k t x ≤ h t x + Fintype.card K := a.rebate_top s c q θ k t x
    unfold D
    linarith only [b,e]
  rw [Ledger.add,Ledger.add,Ledger.add,Ledger.fixed] at cap
  have e := Ledger.exchange (g := f) (Predict.support q P)
    (fun _ _ v => w.earlier q θ v) (w.history_live q θ) hk
    (score_one k δ hd) (fun t x => a.scoreAt_range s c q θ k δ t x hd)
    (a.scoreAt_seen s c q θ k δ) T
  rw [Predict.excess _ _ law] at e
  have v : Ledger.total P T f - Ledger.total P T u ≤
      T + (capScore K k δ)^2*(k*Frames.excess q P) := (le_abs_self _).trans e
  change Ledger.total P T f + Ledger.total P T g ≤
    Ledger.total P T h + Ledger.total P T r + T*(D+1) + _
  linarith only [v,cap]

end CutOverlaps.Dictionary.Layout
