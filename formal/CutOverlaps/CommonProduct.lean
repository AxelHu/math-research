import CutOverlaps.ProductSpan

/-! Equal previous products and guard spellings, as read in the
history, give equality of the exact product before the target.
There is no need for equality of the previous spellings. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A M : Type*} [Monoid M] {f : A → M} {x y : Path A}
    {n s k l : ℕ}

theorem join_exact (hs : n ≤ s)
    (targets : ∀ j < l, part f (j*s) n x = part f (j*s) n y)
    (guards : ∀ j < l, block (j*s+n) (s-n) x = block (j*s+n) (s-n) y) :
    multiply f (l*s) x = multiply f (l*s) y := by
  induction l with
  | zero => simp [multiply]
  | succ l ih =>
    have previous := ih (fun j hj => targets j (by omega)) (fun j hj => guards j (by omega))
    rw [append_guard f hs,append_guard f hs l y,append_target,append_target f n s l y,
      previous,targets l (by omega),part_eq (f := f) (guards l (by omega))]

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {i : ℕ} {B : ℕ → Type*} {q : Tower A n B}

theorem common_product (hs : n ≤ s) (hl : l < k)
    (h : x ∈ (q.history i s k (productLabel f n) l).atPoint y) :
    multiply f (l*s) x = multiply f (l*s) y := by
  apply join_exact hs
  · intro j hj
    unfold part
    rw [Nat.cast_mul]
    exact (product_eq _ _ _ _).mp (Cells.mem_list.mp h.2 j hj)
  · intro j hj
    exact Cells.mem_list.mp h.1.2 j (by omega)

end CutOverlaps.Components
