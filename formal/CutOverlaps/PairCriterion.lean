import CutOverlaps.PairResult
import CutOverlaps.PairConverseBound

/-! The exchanged pair is an exact alternative to a common
coordinate and to the periodic criterion. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open TestGeometry Swap

variable {A : Type*} [Nonempty A] [Fintype A] {f : A → ℝ → ℝ}

theorem SwapPair.excludes_chart (pair : SwapPair f) (sys : Interval f)
    (moves : ¬ ∃ z ∈ segment, ∀ a, f a z = z) : ¬ Nonempty (Chart f) := by
  rintro ⟨q⟩
  obtain ⟨d⟩ := sys.word_data
  obtain ⟨K,pos,high⟩ := q.vanishing sys d moves
  have twice := mul_pos zero_lt_two pos
  obtain ⟨m,small⟩ := exists_pow_lt_of_lt_one (div_pos pair.lo_pos twice) d.small.2
  have h := (lt_div_iff₀' twice).mp small
  let W : Word A m := fun _ => pair.i
  have bound := high (Fin.append W (pair.word false)) (Fin.append W (pair.word true))
    0 origin 1 endpoint
  dsimp only at bound
  rw [product_append,product_append] at bound
  have lower := (pair.bound W origin endpoint).1
  rw [SwapPair.signal_eq,SwapPair.signal_eq] at lower
  have both := le_of_mul_le_mul_right (lower.trans bound) (dist_pos.mpr zero_ne_one)
  have tiny := pow_le_pow_of_le_one d.small.1.le d.small.2.le
    (Nat.le_add_right m (pair.a + (1 + (1 + pair.b))))
  linarith only [h,both,mul_le_mul_of_nonneg_left tiny pos.le]

theorem Interval.swap_pair_iff (sys : Interval f)
    (moves : ¬ ∃ z ∈ segment, ∀ a, f a z = z) :
    Nonempty (SwapPair f) ↔ ¬ Nonempty (Chart f) :=
  ⟨fun ⟨p⟩ => p.excludes_chart sys moves, sys.swap_pair moves⟩

theorem Interval.swap_pair_iff_not_tests (sys : Interval f)
    (moves : ¬ ∃ z ∈ segment, ∀ a, f a z = z)
    {i j : A} {c : ℝ} (hc : c ∈ segment) (fixed : f i c = c) (moved : f j c ≠ c) :
    Nonempty (SwapPair f) ↔ ¬ Tests f i j c := by
  rw [sys.swap_pair_iff moves,periodic_iff sys hc fixed moved]

end CutOverlaps.Line
