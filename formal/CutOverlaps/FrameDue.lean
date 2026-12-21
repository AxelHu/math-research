import CutOverlaps.FramePace

/-! At each interior start keep just two variable costs, the
conditional projection errors and the one-copy entropy difference.
The selected row, anchor and error profiles may depend on the start. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells Transfer
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (a : Pace (Fintype.card K)) (t : ℕ) (x : Samples p)

def due (e g : ℝ) :=
  ∃ j : Fin m, j ∉ w.old p t x ∧ ∃ v : Space K,
    ∃ f : ℕ → Fin (w.currentRows p θ t x j).size → ℝ,
      Packet.tests p w.mark (w.field p x) θ t x j v a.q a.k a.δ f ∧
      Packet.errors p w.mark (w.field p x) θ t x j a.q f ≤ e ∧
      w.endCharge p θ t x (insert j (w.old p t x)) a.span -
        Packet.charge p w.mark (w.field p x) θ t x j v a.span ≤ g

def booked :=
  ∑ i ∈ range a.q, w.quoted p θ a.η a.span (a.delay i) t x

def accrued (f : ℕ → Samples p → ℝ) :=
  if w.interior p a.span t x then f t x else 0

theorem due_bound [Nonempty K] {e g : ℕ → Samples p → ℝ}
    (h : w.interior p a.span t x → w.due p θ a t x (e t x) (g t x)) :
    a.weight*w.booked p θ a t x ≤
      a.fixed + w.accrued p a t x e + a.r*w.accrued p a t x g := by
  by_cases b : w.interior p a.span t x
  · obtain ⟨j,hj,v,f,c,d,r⟩ := h b
    have hw := w.window p θ t x (w.old p t x) j v hj
      (w.interior_holds p t x b a.room) c a.margin.le a.threshold a.copies a.offset a.l
    simp only [booked,quoted,accrued,if_pos b,Pace.fixed,Pace.weight,Pace.delay,
      ←Nat.add_assoc]
    unfold Pace.span at r
    linarith only [hw,d,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg a.r : 0 ≤ (a.r:ℝ))]
  simpa only [booked,quoted,accrued,if_neg b,sum_const_zero,mul_zero,add_zero] using a.fixed_nn

end CutOverlaps.Dictionary.Frames
