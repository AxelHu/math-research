module
public import CommutingLifts.MeridianWindows

/-!
# Marked windows in the two-axis recursion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Blowdown

open Finset
open scoped Classical
open Branch.Windows

variable {S : ℕ → Prop} {m d : ℕ} {R : Type*} [CommRing R]

/-- A moving marker raises every active count for the duration of a segment.
The local comparison retains the changed death factors, without dividing. -/
lemma shifted_event (hm : closed S m) (hd : closed S d) (i r : ℕ)
    (s L t a : R) (unit : L*t = 1) :
    L ^ (live S m d i + r).choose 2 *
      braid s L t a (live S m d i + r) (event S m d i) =
    L ^ (live S m d (i+1) + r).choose 2 *
      cell s L a (live S m d i + r) (event S m d i) := by
  have step := transition hm hd i
  cases e : event S m d i <;> rw [e] at step <;> dsimp only at step
  · rw [step, braid, cell]
  · rw [step, Nat.add_right_comm _ 1 r, choose_step, pow_add, braid, cell, mul_one, mul_comm]
  · rw [step, Nat.add_right_comm _ 1 r, choose_step, pow_add, braid, cell, Nat.add_sub_cancel]
    have inv : L ^ (live S m d (i+1) + r) * t ^ (live S m d (i+1) + r) = 1 := by
      rw [← mul_pow, unit, one_pow]
    rw [mul_comm (L ^ (live S m d (i+1) + r)), mul_assoc, mul_add, inv, mul_comm _ a]
  · rw [step, braid, cell]

/-- Segment beginning at any physical position, including skipped events. -/
theorem shifted_window (hm : closed S m) (hd : closed S d) (i k r : ℕ)
    (s L t a : R) (unit : L*t = 1) :
    L ^ (live S m d i + r).choose 2 *
      (∏ h ∈ range k, braid s L t a (live S m d (i+h) + r) (event S m d (i+h))) =
    L ^ (live S m d (i+k) + r).choose 2 *
      (∏ h ∈ range k, cell s L a (live S m d (i+h) + r) (event S m d (i+h))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ih, prod_range_succ, mul_right_comm,
      shifted_event hm hd (i+k) r s L t a unit, Nat.add_succ, ← Nat.add_one, mul_right_comm, mul_assoc, Nat.add_assoc]

lemma remove_marker (L t a : R) (unit : L*t = 1) (l : ℕ) :
    L ^ (l+1).choose 2 * (t^l + a) = L ^ l.choose 2 * (1 + a * L^l) := by
  have inv : L^l * t^l = 1 := by rw [← mul_pow, unit, one_pow]
  rw [choose_step, pow_add, mul_comm (L^l), mul_assoc, mul_add, inv, mul_comm (L^l)]

/-- Projector contribution with exactly one moving marker, up to and including
its partial trace. All ordinary factors outside this interval are unchanged. -/
theorem moving_marker (hm : closed S m) (hd : closed S d) (i k : ℕ)
    (s L t a : R) (unit : L*t = 1) :
    L ^ (live S m d i).choose 2 * L ^ live S m d i *
      (∏ h ∈ range k, braid s L t a (live S m d (i+h) + 1) (event S m d (i+h))) *
      (t ^ live S m d (i+k) + a) =
    L ^ (live S m d (i+k)).choose 2 * (1 + a * L ^ live S m d (i+k)) *
      (∏ h ∈ range k, cell s L a (live S m d (i+h) + 1) (event S m d (i+h))) := by
  rw [← pow_add, add_comm _ (live S m d i), ← choose_step,
    shifted_window hm hd i k 1 s L t a unit, mul_right_comm, remove_marker L t a unit]

/-- Precise old terminals whose factors change in the moving window. -/
def terminal (S : ℕ → Prop) (m d g : ℕ) := gen S m g ∧ ¬gen S m (g+d)

theorem death_iff (hd : closed S d) (i : ℕ) :
    event S m d i = .death ↔ prev (terminal S m d) d i := by
  by_cases a : d ≤ i
  · have e : prev S (m+d) i ↔ prev S m (i-d) := by
      rw [← prev_prev]
      exact and_iff_right a
    have b : S (i-d) → S i := fun h => prev_closed hd ⟨a,h⟩
    simp only [event, prev, terminal, gen, a, true_and, Nat.sub_add_cancel a] at *
    split_ifs <;> simp_all
  · simp [event, prev, a, show ¬m + d ≤ i by omega]
    split_ifs <;> simp

lemma first_factor (k h : ℕ) (le : h ≤ k) (L t a : R) (unit : L*t = 1) :
    L^k * (t^h + a) = L^(k-h) * (1 + a*L^h) := by
  conv => lhs; lhs; rw [← Nat.sub_add_cancel le, pow_add]
  rw [mul_assoc, mul_add, ← mul_pow, unit, one_pow, mul_comm (L^h) a]

/-- The initial term for both axes. The new generator at negative
position attacks old generators in the first d positions. -/
theorem initial_marker (hm : closed S m) (md : m ≤ d) (L t a : R) (unit : L*t = 1) :
    L * L^(2*m) * (t^(hit S m + 1) + a) *
        L^(d-m-hit S (d-m)) * (t^live S m d d + a) =
    L^(m-hit S m + (d-hit S d)) * (1 + a*L^(hit S m + 1)) * (1 + a*L^live S m d d) := by
  have b := bound S m
  have c := bound S d
  have e := split_hits hm d
  have f : live S m d d = hit (gen S m) d := by simp [live]
  have eq : d - m - hit S (d-m) + m = d - hit S (d-m) := by
    have := bound S (d-m)
    omega
  have h₁ := first_factor (1+m) (hit S m + 1) (by omega) L t a unit
  have h₂ := first_factor (d - hit S (d-m)) (live S m d d) (by omega) L t a unit
  rw [show 1 + m - (hit S m + 1) = m - hit S m by omega] at h₁
  rw [show d - hit S (d-m) - live S m d d = d-hit S d by omega] at h₂
  calc
    _ = (L^(1+m) * (t^(hit S m + 1) + a)) *
        (L^(d-hit S (d-m)) * (t^live S m d d + a)) := by
      rw [← eq, two_mul]
      simp only [pow_add, pow_one]
      ac_rfl
    _ = _ := by rw [h₁, h₂, pow_add L (m-hit S m) (d-hit S d)]; ac_rfl

/-- Number of events actually read by the recursion in a physical interval. -/
def steps (S : ℕ → Prop) (period i k : ℕ) :=
  ∑ h ∈ range k, if prev S period (i+h) then 0 else 1

theorem erased (S : ℕ → Prop) (p i k : ℕ) :
    steps S p i k + hit S (i+k-p) = k + hit S (i-p) := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    unfold steps at *
    rw [sum_range_succ, ← add_assoc i k 1, shifted]
    split_ifs <;> omega

theorem ordered_lengths (S : ℕ → Prop) (i : ℕ) (md : m ≤ d) :
    steps S (m+d) i m ≤ steps S (m+d) i d := by
  suffices Monotone (steps S (m+d) i) from this md
  apply monotone_nat_of_le_succ
  intro n
  unfold steps
  rw [sum_range_succ]
  omega

/-- Processing the shorter word leaves exactly the zeros in the second.
This is the width at the point where the loop changes sides. -/
theorem next_loop (hm : closed S m) (d i : ℕ) :
    steps S (m+d) (i+m) d + live S m d i = steps S (m+d) i d := by
  have e := erased S (m+d) (i+m) d
  have f := erased S (m+d) i d
  have a := split_hits hm i
  have b := split_hits hm (i-d)
  have c := mono (gen S m) (Nat.sub_le i d)
  rw [show i+m+d-(m+d) = i by omega, show i+m-(m+d) = i-d by omega] at e
  rw [show i+d-(m+d) = i-m by omega] at f
  rw [show i-d-m = i-(m+d) by omega] at b
  unfold live
  omega

theorem empty_words (hm : closed S m) (pos : 0 < m) (i : ℕ)
    (gone : steps S (m+d) i m = 0) :
    steps S (m+d) i d = 0 := by
  have mono' : Monotone (steps S (m+d) i) := by
    apply monotone_nat_of_le_succ
    intro n
    unfold steps
    rw [sum_range_succ]
    omega
  have full (h : ℕ) : prev S (m+d) (i+h) := by
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      by_cases small : h < m
      · have u := mono' (show h+1 ≤ m from small)
        unfold steps at u gone
        rw [sum_range_succ] at u
        split_ifs at u with e
        · exact e
        · omega
      · obtain ⟨a,b⟩ := ih (h-m) (by omega)
        exact ⟨by omega, by simpa only [show i+(h-m)-(m+d)+m = i+h-(m+d) by omega] using hm _ b⟩
  simp [steps, full]

end Blowdown

end
end CommutingLifts
