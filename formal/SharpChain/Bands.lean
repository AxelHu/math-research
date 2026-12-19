import SharpChain.PairMass
import Mathlib.Tactic.NormNum

/-! The diagonal and the neighboring upper and lower diagonals of a
nonnegative symmetric matrix. -/

noncomputable section
namespace SharpChain

open scoped Classical

/-- All ranks appearing in the finite outside support are internal.
Index zero in the sum corresponds to rank one. -/
theorem sum_levels {α : Type*} {d : ℕ} {V : Finset α} {r : α → ℕ}
    (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (f : α → ℝ) :
    (∑ i ∈ Finset.range (d-1), ∑ x ∈ level V r (i+1), f x) = ∑ x ∈ V, f x := by
  simp only [level, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hr := hf x hx
  have hmem : r x - 1 ∈ Finset.range (d-1) := Finset.mem_range.mpr (by omega)
  have e (i : ℕ) : r x = i+1 ↔ r x - 1 = i := by omega
  simp only [e]
  simp [hmem]

theorem sum_levelMass {α : Type*} {d : ℕ} {V : Finset α} {r : α → ℕ}
    (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (w : α → ℝ) :
    ∑ i ∈ Finset.range (d-1), levelMass V r w (i+1) = ∑ x ∈ V, w x :=
  sum_levels hf w

theorem three_bands (n : ℕ) (F : ℕ → ℕ → ℝ)
    (hn : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i) :
    (∑ i ∈ Finset.range n, F i i) + 2 * ∑ i ∈ Finset.range (n-1), F i (i+1) ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), F i j) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j) +
          2 * (∑ i ∈ Finset.range n, F i n) + F n n := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      have hrow : (∑ j ∈ Finset.range n, F n j) = ∑ j ∈ Finset.range n, F j n :=
        Finset.sum_congr rfl (fun j _ => hs n j)
      rw [Finset.sum_add_distrib, hrow]
      ring
    rw [hstep, Finset.sum_range_succ]
    cases n with
    | zero => simp
    | succ k =>
      change (∑ i ∈ Finset.range (k+1), F i i) + F (k+1) (k+1) +
        2 * (∑ i ∈ Finset.range (k+1), F i (i+1)) ≤ _
      rw [Finset.sum_range_succ (fun i => F i (i+1))]
      have ha : F k (k+1) ≤ ∑ i ∈ Finset.range (k+1), F i (k+1) :=
        Finset.single_le_sum (f := fun i => F i (k+1)) (fun i _ => hn i (k+1))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      calc
        _ = ((∑ i ∈ Finset.range (k+1), F i i) +
            2 * ∑ i ∈ Finset.range k, F i (i+1)) +
              2 * F k (k+1) + F (k+1) (k+1) := by ring
        _ ≤ _ := add_le_add_left (add_le_add ih (mul_le_mul_of_nonneg_left ha (by norm_num))) _

variable {α : Type*} [PartialOrder α] {r : α → ℕ} {d : ℕ} {V : Finset α}
variable {w : α → ℝ}

theorem crossMass_levels (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (w : α → ℝ) :
    crossMass V V w =
      ∑ i ∈ Finset.range (d-1), ∑ j ∈ Finset.range (d-1),
        crossMass (level V r (i+1)) (level V r (j+1)) w := by
  have side (T : Finset α) : ∑ i ∈ Finset.range (d-1),
      crossMass (level V r (i+1)) T w = crossMass V T w := by
    simp only [crossMass]
    exact sum_levels hf _
  rw [← side V]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossMass_comm, ← side (level V r (i+1))]
  exact Finset.sum_congr rfl fun _ _ => crossMass_comm _ _ _

theorem outside_bands (hr : RectRank r) (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d)
    (hw : ∀ x ∈ V, 0 ≤ w x) :
    (∑ i ∈ Finset.range (d-1), (levelMass V r w (i+1) ^ 2 - levelSquare V r w (i+1))) +
      2 * ∑ i ∈ Finset.range (d-2), adjacent V r w (i+1) ≤ crossMass V V w := by
  rw [crossMass_levels hf]
  simp_rw [← crossMass_level hr]
  exact three_bands (d-1)
    (fun i j => crossMass (level V r (i+1)) (level V r (j+1)) w)
    (fun _ _ => crossMass_nonneg (fun x hx => hw x (mem_level.mp hx).1)
      (fun y hy => hw y (mem_level.mp hy).1)) (fun _ _ => crossMass_comm _ _ _)

end SharpChain
