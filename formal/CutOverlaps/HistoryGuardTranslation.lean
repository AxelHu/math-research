import CutOverlaps.HistoryGuardPad

/-! In any place a translation is a sum of prefix-scaled digits.
Isometric nonarchimedean places require no length factor. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A] (v : AbsoluteValue ℂ ℝ)

theorem digit (q : Sim.Frame A) :
    ∃ B : ℝ, 0 < B ∧ ∀ a, v (q.b a) ≤ B := by
  refine ⟨(∑ a, v (q.b a)) + 1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => v.nonneg _) zero_lt_one,fun a => ?_⟩
  exact (Finset.single_le_sum (f := fun a => v (q.b a))
    (fun _ _ => v.nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_right zero_le_one)

omit [Fintype A] in
theorem unit (same : ∀ a, v (q.a a) = 1) (w : List A) : v (lin q w) = 1 := by
  induction w with
  | nil => simp [lin_nil]
  | cons a w ih => rw [lin_cons,map_mul,same,ih,one_mul]

omit [Fintype A] in
theorem nonarch (same : ∀ a, v (q.a a) = 1) (na : IsNonarchimedean v)
    {B : ℝ} (pb : 0 < B) (bound : ∀ a, v (q.b a) ≤ B) (w : List A) :
    v (shift q w) ≤ B := by
  induction w with
  | nil => rw [shift_nil,map_zero]; exact pb.le
  | cons a w ih =>
    rw [shift_cons]
    apply (na _ _).trans
    rw [map_mul,same,one_mul]
    exact max_le ih (bound a)

omit [Fintype A] in
theorem translation {B H : ℝ} (bound : ∀ a, v (q.b a) ≤ B)
    (h : ∀ j ≤ w.length, v (lin q (w.take j)) ≤ H) : v (shift q w) ≤ w.length * H * B := by
  induction w using List.reverseRecOn with
  | nil => simp [shift_nil]
  | append_singleton w a ih =>
    have vj (j : ℕ) (hj : j ≤ w.length) : v (lin q (w.take j)) ≤ H := by
      have key := h j (by simp; omega)
      rwa [List.take_append_of_le_length hj] at key
    have vw := vj w.length le_rfl
    rw [List.take_length] at vw
    rw [shift_append]
    refine (v.add_le _ _).trans ?_
    rw [map_mul,shift_cons,shift_nil,mul_zero,zero_add,List.length_append,
      List.length_singleton,Nat.cast_add,Nat.cast_one]
    have prod := mul_le_mul vw (bound a) (v.nonneg _) ((v.nonneg _).trans vw)
    linarith [ih vj]

end CutOverlaps.History.Sets.Guard
