import CutOverlaps.HistoryGuardBias

/-! The padding is fixed before any absolute value is examined.
Its integer multiplicities approximate the biased profile at every
place, with a rounding error independent of length. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A] (v : AbsoluteValue ℂ ℝ)

omit [Fintype A] in
theorem spell (m : A → ℕ) (E : Finset A) :
    ∃ w : List A, ∀ a : A, w.count a = if a ∈ E then m a else 0 := by
  induction E using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert a E ha ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨List.replicate (m a) a ++ w,fun b => ?_⟩
    rw [List.count_append,hw]
    by_cases e : b = a
    · subst b
      simp [ha]
    simp [List.count_replicate,e,Ne.symm e]

namespace Series
variable (r : Series q s)

def pad (t : ℝ) (i : ℕ) : List A :=
  (spell (fun a => ⌊r.weight t a * r.n i⌋₊) Finset.univ).choose

theorem pad_count (t : ℝ) (i : ℕ) (a : A) :
    (r.pad t i).count a = ⌊r.weight t a * r.n i⌋₊ := by
  simpa only [if_pos (Finset.mem_univ a)] using
    (spell (fun b => ⌊r.weight t b * r.n i⌋₊) Finset.univ).choose_spec a

theorem pad_close {t : ℝ} (ht : 0 < t) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      |Real.log (v (lin q (r.pad t i))) - bias v r t * r.n i| ≤ ε * r.n i := by
  have top := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp r.go).const_mul_atTop pos
  filter_upwards [top.eventually (eventually_ge_atTop (∑ a, |Real.log (v (q.a a))|))] with i bound
  rw [log_lin,bias,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ bound)
  apply Finset.sum_le_sum
  intro a _
  rw [mul_right_comm (r.weight t a),←sub_mul,abs_mul,pad_count]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  have nonneg := mul_nonneg (r.weight_nonneg ht.le a) (Nat.cast_nonneg (α := ℝ) (r.n i))
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le nonneg))]
  linarith [Nat.lt_floor_add_one (r.weight t a * r.n i)]


end Series

end CutOverlaps.History.Sets.Guard
