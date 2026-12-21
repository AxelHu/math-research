import CutOverlaps.ScoreBounds
import CutOverlaps.EventDrift

/-! Block information on an arbitrary event. The additive
constant is uniform both in the event and in the grid. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Chunk
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {B : Set (Path A)}

theorem localized_total (mB : MeasurableSet B) (Z F : Cells (Path A)) (m k : ℕ)
    (pos : 0 < m)
    (cheap : ∀ n < k*m, entropy p.law univ (Grid.moved F n) ((words A n).pair Z) ≤ 2) :
    (∫ x in B, Drift.total (shift m) (reward p (words A m) F) k x ∂p.law)
      - k*(exteriorInfo p m+2) ≤
      (∫ x in B, score p.law univ Z (trivialCells A) x ∂p.law) + 1 := by
  let f := reward p (words A m) F
  have it := reward_integrable p (words A m) F
  have lower : ∀ i ≤ k, (∫ x in B, Drift.total (shift m) f i x ∂p.law)
      - i*(exteriorInfo p m+2) ≤ potential p B Z (i*m) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [Drift.total,empty]
    | succ i ih =>
      intro le
      have eq : Drift.total (shift m) f (i+1) =
          fun x => Drift.total (shift m) f i x + f (shift ((i*m:ℕ):ℤ) x) := by
        funext x
        rw [Drift.total,Finset.sum_range_succ,shift_iterate,Nat.cast_mul]
        rfl
      have int : Integrable (Drift.total (shift m) f i) p.law := Drift.total_integrable (shift_preserving p m) it i
      have tail : Integrable (fun x => f (shift ((i*m:ℕ):ℤ) x)) p.law :=
        (shift_preserving p ((i*m:ℕ):ℤ)).integrable_comp_of_integrable it
      rw [eq,integral_add int.integrableOn tail.integrableOn,Nat.cast_succ,Nat.succ_mul]
      have step := localized_step p mB Z F (i*m) m (cheap _ (Nat.mul_lt_mul_of_pos_right le pos))
      change potential p B Z (i*m) + (∫ x in B, f (shift ((i*m:ℕ):ℤ) x) ∂p.law) -
        (exteriorInfo p m + 2) ≤ _ at step
      linarith only [ih (by omega),step]
  exact (lower k le_rfl).trans (ceiling p mB Z _)

end CutOverlaps.Chunk
