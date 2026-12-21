import CutOverlaps.NestedLoss

/-! The row profile inside the initial history can be read as a
single error on the later physical cell. All other rows integrate out. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Packet
variable (θ : K → Fin 3) (t : ℕ) (x : Samples q) (j : Fin m)

def errorNow (k : ℕ) (δ : ℝ) :=
  rowError (q j) (a.mark s j) ((a.frames s c).field q x j) θ t k δ
    (Rectangle.value q j x)

theorem now_known {y : Samples q}
    (hy : y ∈ ((a.frames s c).history q θ t).atPoint x) (k : ℕ) (δ : ℝ) :
    a.errorNow s c q θ t y j k δ = a.errorNow s c q θ t x j k δ := by
  let w := a.frames s c
  have key : w.key q θ t x j (Rectangle.value q j y) = w.key q θ t x j (Rectangle.value q j x) :=
    (show y ∈ Rectangle.box q (w.key q θ t x) x from (w.shape q θ t x) ▸ hy) j
  unfold errorNow Frames.field
  rw [(a.frames s c).same q θ hy]
  exact row_same _ _ _ _ _ _ _ key

theorem current_remainder :
    a.currentRead s c q θ t x j = remainderAt (q j) (a.mark s j)
      ((a.frames s c).field q x j) θ t (x j) := by
  funext z
  let w := a.frames s c
  let v := ((w.currentRows q θ t x) j).value z
  have h : (Reference.grid θ).cell t (w.field q x j v) =
      (Reference.grid θ).cell t (a.location s c q j x) :=
    (Prod.mk.inj (part_known (q j) (w.key q θ t x j) (x j) z)).2
  change (2:ℝ)^t • w.field q x j v - a.anchor s c q θ t x j =
    withinGrid θ t (w.field q x j v)
  rw [withinGrid,h,anchor,smul_sub,sub_add_eq_sub_sub]

variable (b : Frames.Pace (Fintype.card K))

theorem profile_level (i : ℕ) (z : Fin (((a.frames s c).currentRows q θ t x) j).size) :
    a.profile s c q θ b t x j i z =
      rowError (q j) (a.mark s j) ((a.frames s c).field q x j) θ (t+i*b.k) b.k b.δ
        ((((a.frames s c).currentRows q θ t x) j).value z) := by
  rw [profile,current_remainder]
  exact nested_loss _ _ _ _ _ _ _ _ _ z

theorem level_average (i : ℕ) :
    (∫ z, a.profile s c q θ b t x j i z ∂(((a.frames s c).currentRows q θ t x) j).mass) =
      Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t)
        (fun y => a.errorNow s c q θ (t+i*b.k) y j b.k b.δ) x := by
  let w := a.frames s c
  let g := rowError (q j) (a.mark s j) (w.field q x j) θ (t+i*b.k) b.k b.δ
  simp_rw [profile_level]
  have d : (∫ z, g ((w.currentRows q θ t x j).value z) ∂(w.currentRows q θ t x j).mass) =
      Cell.average (q j) (w.key q θ t x j) g (Rectangle.value q j x) :=
    part_integral _ _ _ _
  refine d.trans ?_
  rw [Ledger.avg,Kernel.mean _ _ (w.history_live q θ t x),w.shape]
  symm
  apply Rectangle.by_value
  intro y hy
  have same := w.same q θ (k := t) (x := x) (y := y) (by rw [w.shape]; exact hy)
  unfold errorNow Frames.field
  unfold w at same
  rw [same]
  rfl

end CutOverlaps.Dictionary.Layout
