import CutOverlaps.ProjectionRow

/-! On the product history the score is cheap. The entire loss on
the marked row and the conditional reference price of its score fit
inside the true current-row debit, up to a fixed dimension loss. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ) (j : Fin m) (t : ℕ) (x : Samples q)

theorem scored_forecast :
    Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t) (a.scored s c q θ k δ j t) x =
      ∫ z, a.offer s c q θ k δ j (a.marker s c q j x) t x (a.currentRead s c q θ t x j z)
        ∂((a.frames s c).currentRows q θ t x j).mass := by
  let w := a.frames s c
  let g := a.offer s c q θ k δ j (a.marker s c q j x) t x
  let G z := g (withinGrid θ t (w.field q x j z))
  have d : (∫ z, G ((w.currentRows q θ t x j).value z) ∂(w.currentRows q θ t x j).mass) =
      Cell.average (q j) (w.key q θ t x j) G (Rectangle.value q j x) :=
    part_integral _ _ _ _
  rw [current_remainder]
  refine Eq.trans ?_ d.symm
  rw [Ledger.avg,Kernel.mean _ _ (w.history_live q θ t x),w.shape]
  apply Rectangle.by_value
  intro y hy
  have h : y ∈ (w.history q θ t).atPoint x := by rw [w.shape]; exact hy
  rw [a.scored_read s c q θ k δ j t x h]
  change g (withinGrid θ t (w.field q y j (Rectangle.value q j y))) = _
  unfold G Frames.field
  rw [w.same q θ h]

theorem scored_upper :
    Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t) (a.scored s c q θ k δ j t) x +
      a.errorNow s c q θ t x j k δ ≤ a.debit s c q θ k t x j + 2*δ*k + (1+blur K) := by
  let w := a.frames s c
  let d := w.currentRows q θ t x j
  rw [a.scored_forecast]
  change _ ≤ H d.mass k (a.currentRead s c q θ t x j) + _ + _
  rw [current_remainder]
  exact quote_upper d.mass (remainderAt (q j) (a.mark s j) (w.field q x j) θ t (x j)) k δ

end CutOverlaps.Dictionary.Layout
