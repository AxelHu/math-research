import CutOverlaps.HistoryExchange

/-! No started row changes status inside an interior window.
Only label data are needed to decide whether a window qualifies. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Cells
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E)
    (D t : ℕ) (x : Samples p)

def interior : Prop := t+D < w.stop (w.marks p x) ∧
  ∀ j, w.start (w.marks p x) j ≤ t ∨ t+D < w.start (w.marks p x) j

def old := univ.filter fun j => w.start (w.marks p x) j ≤ t

theorem interior_known (θ : K → Fin 3) {n : ℕ} {y : Samples p}
    (h : y ∈ (w.history p θ n).atPoint x) : w.interior p D t y ↔ w.interior p D t x := by
  simp only [interior,w.same p θ h]

theorem old_iff (h : w.interior p D t x) {s : ℕ} (hs : s ≤ D) (j : Fin m) :
    w.active p (t+s) j x ↔ j ∈ w.old p t x := by
  simp only [active,old,mem_filter,mem_univ,true_and]
  have loo := h.1
  have hj := h.2 j
  omega

theorem interior_holds {q k b l : ℕ} (h : w.interior p (q*k+l) t x) (hb : b ≤ l) :
    w.holds p t x (w.old p t x) q k b := by
  intro i hi j
  rw [Nat.add_assoc]
  exact w.old_iff p (q*k+l) t x h
    (Nat.add_le_add (Nat.mul_le_mul_right _ hi.le) hb) j

end CutOverlaps.Dictionary.Frames
