import CutOverlaps.WordCost

/-! A nested family of finite-word labels with arbitrary codomains.
The realized surprise is computed from the law of the actual
process. No summability assumption on the increments is needed. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

structure Tower (A : Type*) (n : ℕ) (B : ℕ → Type*) where
  label : ∀ i, Word A n → B i
  refines : ∀ i x y, label (i+1) x = label (i+1) y → label i x = label i y

namespace Tower

variable {A : Type*} {n : ℕ} {B : ℕ → Type*} (q : Tower A n B)

def event (i : ℕ) (x : Path A) :=
  {y : Path A | q.label i (block 0 n y) = q.label i (block 0 n x)}

theorem nested (i : ℕ) (x : Path A) : q.event (i+1) x ⊆ q.event i x :=
  fun _ h => q.refines i _ _ h

theorem contains (i : ℕ) (x : Path A) : wordEvent (block 0 n x) ⊆ q.event i x :=
  fun _ h => congrArg (q.label i) h

variable [MeasurableSpace A] (p : Process A)

def mass (i : ℕ) (x : Path A) := p.law.real (q.event i x)

def increment (i : ℕ) (x : Path A) :=
  bits (p.law.real (q.event (i+1) x ∩ q.event i x) / q.mass p i x)

theorem increment_ratio (i : ℕ) (x : Path A) :
    q.increment p i x = bits (q.mass p (i+1) x / q.mass p i x) := by
  rw [increment,inter_eq_left.mpr (q.nested i x)]
  rfl

theorem depends (i : ℕ) : Depends n (q.increment p i) := by
  intro x y h
  unfold increment mass event
  rw [h]

theorem mass_le (i : ℕ) (x : Path A) : q.mass p i x ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem increment_nonneg (i : ℕ) (x : Path A) : 0 ≤ q.increment p i x := by
  rw [q.increment_ratio]
  refine bits_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) ?_
  have h : q.mass p (i+1) x ≤ q.mass p i x := measureReal_mono (q.nested i x)
  rcases eq_or_lt_of_le (show 0 ≤ q.mass p i x from measureReal_nonneg) with hz|hpos
  · rw [←hz,div_zero]
    exact zero_le_one
  exact (div_le_one hpos).mpr h

variable [MeasurableSingletonClass A] [Fintype A]

theorem event_measurable (i : ℕ) (x : Path A) : MeasurableSet (q.event i x) :=
  prefix_measurable (fun w => q.label i w = q.label i (block 0 n x))

theorem increment_integrable [Nonempty A] (i : ℕ) : Integrable (q.increment p i) p.law :=
  (q.depends p i).integrable p.law

theorem mass_pos (hp : p.Positive) (i : ℕ) (x : Path A) : 0 < q.mass p i x :=
  lt_of_lt_of_le (p.cylinder_pos hp (block 0 n x)) (measureReal_mono (q.contains i x))

theorem difference (hp : p.Positive) (i : ℕ) (x : Path A) :
    q.increment p i x = bits (q.mass p (i+1) x) - bits (q.mass p i x) := by
  rw [q.increment_ratio,bits,bits,bits,Real.log_div
    (q.mass_pos p hp _ _).ne' (q.mass_pos p hp _ _).ne']
  ring

theorem total (hp : p.Positive) (t : Finset ℕ) (x : Path A) :
    ∑ i ∈ t, q.increment p i x ≤ information p n x := by
  let N := t.sup id + 1
  have sub : t ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    _ ≤ ∑ i ∈ Finset.range N, q.increment p i x :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => q.increment_nonneg p i x)
    _ = ∑ i ∈ Finset.range N, (bits (q.mass p (i+1) x) - bits (q.mass p i x)) :=
      Finset.sum_congr rfl fun i _ => q.difference p hp i x
    _ = bits (q.mass p N x) - bits (q.mass p 0 x) :=
      Finset.sum_range_sub (fun i => bits (q.mass p i x)) N
    _ ≤ bits (q.mass p N x) := sub_le_self _
      (bits_nonneg measureReal_nonneg (q.mass_le p 0 x))
    _ ≤ _ := by
      have low : 0 < wordProb p (block 0 n x) := p.cylinder_pos hp _
      have a : wordProb p (block 0 n x) ≤ q.mass p N x := measureReal_mono (q.contains N x)
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log low a)) log_two_pos.le

end Tower
end CutOverlaps
