module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Two active windows for the marked recursion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Branch

open Finset
open scoped Classical

namespace Windows

/-- Positions below zero are read as gaps. -/
def prev (S : ℕ → Prop) (m i : ℕ) : Prop := m ≤ i ∧ S (i-m)

def hit (S : ℕ → Prop) (n : ℕ) := ∑ i ∈ range n, if S i then 1 else 0

def gen (S : ℕ → Prop) (m i : ℕ) : Prop := S i ∧ ¬prev S m i

def live (S : ℕ → Prop) (m d i : ℕ) :=
  hit (gen S m) i - hit (gen S m) (i-d)

def closed (S : ℕ → Prop) (m : ℕ) := ∀ i, S i → S (i+m)

variable {S : ℕ → Prop} {m d i : ℕ}

@[simp] lemma hit_zero (S : ℕ → Prop) : hit S 0 = 0 := by
  simp [hit]

lemma hit_succ (S : ℕ → Prop) (n : ℕ) :
    hit S (n+1) = hit S n + if S n then 1 else 0 := sum_range_succ _ n

lemma mono (S : ℕ → Prop) : Monotone (hit S) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hit_succ]
  omega

lemma bound (S : ℕ → Prop) (n : ℕ) : hit S n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [hit_succ]; split <;> omega

lemma prev_closed (h : closed S m) (a : prev S m i) : S i := by
  obtain ⟨mi, si⟩ := a
  simpa [Nat.sub_add_cancel mi] using h _ si

lemma prev_prev (S : ℕ → Prop) (m d i : ℕ) :
    prev (prev S m) d i ↔ prev S (m+d) i := by
  simp only [prev, Nat.sub_sub, add_comm d m]
  constructor
  · rintro ⟨hd, hm, a⟩
    exact ⟨by omega, a⟩
  · rintro ⟨h, a⟩
    exact ⟨by omega, by omega, a⟩

lemma prev_gen (S : ℕ → Prop) (m d i : ℕ) :
    prev (gen S m) d i ↔ prev S d i ∧ ¬prev S (m+d) i := by
  rw [← prev_prev]
  simp only [prev, gen]
  tauto

lemma shifted (S : ℕ → Prop) (m n : ℕ) :
    hit S (n+1-m) = hit S (n-m) + if prev S m n then 1 else 0 := by
  by_cases h : m ≤ n
  · rw [show n+1-m = n-m+1 by omega, hit_succ]
    simp [prev, h]
  · rw [show n+1-m = 0 by omega, show n-m = 0 by omega]
    simp [prev, h]

lemma split_hits (h : closed S m) (n : ℕ) :
    hit (gen S m) n + hit S (n-m) = hit S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hit_succ, shifted, hit_succ S n]
    by_cases a : prev S m n
    · simp [gen, a, prev_closed h a]
      omega
    · simp [gen, a]
      omega

theorem exchange (hm : closed S m) (hd : closed S d) (n : ℕ) :
    live S m d n = live S d m n := by
  have a := split_hits hm n
  have b := split_hits hm (n-d)
  have c := split_hits hd n
  have e := split_hits hd (n-m)
  rw [Nat.sub_sub, add_comm d m] at b
  rw [Nat.sub_sub] at e
  unfold live
  omega

lemma live_step (S : ℕ → Prop) (m d i : ℕ) :
    live S m d (i+1) + (if prev (gen S m) d i then 1 else 0) =
      live S m d i + (if gen S m i then 1 else 0) := by
  have u := mono (gen S m) (Nat.sub_le i d)
  have v := mono (gen S m) (Nat.sub_le (i+1) d)
  rw [hit_succ, shifted] at v
  unfold live
  rw [hit_succ, shifted]
  omega

/-- Whether one event adds a generator, removes a terminal one, or
does not change the active count. -/
inductive Event
  | gap
  | birth
  | death
  | pass
  deriving DecidableEq

def event (S : ℕ → Prop) (m d i : ℕ) : Event :=
  if ¬S i then .gap else
  if prev S (m+d) i then .pass else
  if prev S m i then (if prev S d i then .death else .pass)
  else (if prev S d i then .pass else .birth)

theorem transition (hm : closed S m) (hd : closed S d) (i : ℕ) :
    match event S m d i with
    | .gap | .pass => live S m d (i+1) = live S m d i
    | .birth => live S m d (i+1) = live S m d i + 1
    | .death => live S m d i = live S m d (i+1) + 1 := by
  have e := live_step S m d i
  have m1 : prev S m i → S i := prev_closed hm
  have d1 : prev S d i → S i := prev_closed hd
  have joint : prev S (m+d) i → prev S m i ∧ prev S d i := by
    intro a
    have u := (prev_prev S m d i).mpr a
    have v := (prev_prev S d m i).mpr (add_comm m d ▸ a)
    exact ⟨⟨v.1, prev_closed hd v.2⟩, ⟨u.1, prev_closed hm u.2⟩⟩
  rw [show (if prev (gen S m) d i then 1 else 0 : ℕ) =
      (if prev S d i ∧ ¬prev S (m+d) i then 1 else 0) by simp only [prev_gen]] at e
  by_cases a : prev S (m+d) i
  · obtain ⟨b, c⟩ := joint a
    simp [gen, b, a] at e
    simpa [event, m1 b, a] using e
  by_cases b : prev S m i <;> by_cases c : prev S d i <;> by_cases r : S i <;>
    simp_all [event, gen]

variable {R : Type*} [CommRing R]

/-- The weight in the unmarked recursion. L and t are mutually inverse. -/
def braid (s L t a : R) (l : ℕ) : Event → R
  | .pass => 1
  | .gap => s * L^l
  | .birth => L^l
  | .death => t^(l-1) + a

/-- The two weights in the lattice product. -/
def cell (s L a : R) (l : ℕ) : Event → R
  | .gap => s * L^l
  | .death => 1 + a * L^(l-1)
  | .pass => 1
  | .birth => 1

lemma choose_step (l : ℕ) : (l+1).choose 2 = l + l.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

lemma local_weight (hm : closed S m) (hd : closed S d) (i : ℕ)
    (s L t a : R) (unit : L*t = 1) :
    L ^ (live S m d i).choose 2 * braid s L t a (live S m d i) (event S m d i) =
    L ^ (live S m d (i+1)).choose 2 * cell s L a (live S m d i) (event S m d i) := by
  have step := transition hm hd i
  cases e : event S m d i <;> rw [e] at step <;> dsimp only at step
  · rw [step, braid, cell]
  · rw [step, choose_step, pow_add, braid, cell]
    ring
  · rw [step, choose_step, pow_add, braid, cell, Nat.add_sub_cancel]
    have inv : L ^ live S m d (i+1) * t ^ live S m d (i+1) = 1 := by
      rw [← mul_pow, unit, one_pow]
    rw [mul_comm (L ^ live S m d (i+1)), mul_assoc, mul_add, inv]
    ring
  · rw [step, braid, cell]

theorem path_product (hm : closed S m) (hd : closed S d) (n : ℕ)
    (s L t a : R) (unit : L*t = 1) :
    ∏ i ∈ range n, braid s L t a (live S m d i) (event S m d i) =
    L ^ (live S m d n).choose 2 *
      ∏ i ∈ range n, cell s L a (live S m d i) (event S m d i) := by
  induction n with
  | zero => simp [live]
  | succ n ih =>
    rw [prod_range_succ, ih, prod_range_succ, mul_right_comm, local_weight hm hd n s L t a unit]
    ring

/-- During the d marked steps the first front stays zero.
An extra L occurs exactly when the second front is zero too. -/
def extra (S : ℕ → Prop) (m d i : ℕ) (L : R) : R :=
  if prev S d i ∨ prev S m i then 1 else L

lemma extra_prefix (S : ℕ → Prop) (m d n : ℕ) (h : n ≤ d) (L : R) :
    ∏ i ∈ range n, extra S m d i L = L ^ (n - hit S (n-m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := bound S (n-m)
    have dn : ¬prev S d n := fun e => by have := e.1; omega
    rw [prod_range_succ, ih (by omega), extra, shifted]
    by_cases e : prev S m n
    · simp [e]
    · simp only [dn, e, or_self, ite_false, add_zero]
      rw [show n+1-hit S (n-m) = n-hit S (n-m)+1 by omega, pow_succ]

theorem two_windows (hm : closed S m) (d : ℕ) (L t a : R) (unit : L*t = 1) :
    (∏ i ∈ range d, extra S m d i L) * (t ^ live S m d d + a) =
      L ^ (d - hit S d) + a * L ^ (d - hit S (d-m)) := by
  rw [extra_prefix S m d d le_rfl, mul_add, mul_comm _ a]
  congr 1
  have split := split_hits hm d
  have b := bound S d
  have eq : d - hit S (d-m) = d - hit S d + live S m d d := by
    simp only [live, Nat.sub_self, hit_zero, Nat.sub_zero]
    omega
  rw [eq, pow_add, mul_assoc, ← mul_pow, unit, one_pow, mul_one]

/-- The entire marked product for any finite segment ending with zero
active count, without any hypothesis about coefficients outside the segment. -/
theorem marked_path (hm : closed S m) (hd : closed S d)
    (n : ℕ) (stop : live S m d n = 0)
    (s L t a : R) (unit : L*t = 1) :
    ((∏ i ∈ range n, braid s L t a (live S m d i) (event S m d i)) *
       (∏ i ∈ range d, extra S m d i L)) * (t ^ live S m d d + a) =
     (∏ i ∈ range n, cell s L a (live S m d i) (event S m d i)) *
       (L ^ (d - hit S d) + a * L ^ (d - hit S (d-m))) := by
  rw [mul_assoc, two_windows hm d L t a unit, path_product hm hd n s L t a unit, stop]
  simp

end Windows

end Branch

end
end CommutingLifts
