module
public import Mathlib.Data.Nat.Choose.Basic

/-!
# All admissible Hilbert functions in the dimension comparison
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

/-- Total size of the compulsory ascending part 1,2,...,d. -/
def triangle : ℕ → ℕ
  | 0 => 0
  | d+1 => triangle d + (d+1)

theorem le_triangle (d : ℕ) : d ≤ triangle d := by
  cases d <;> simp [triangle]

theorem triangle_eq (d : ℕ) : triangle d = (d+1).choose 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [triangle, ih, Nat.choose_succ_succ' (d+1) 1, Nat.choose_one_right, Nat.add_comm]

/-- Weakly decreasing positive tail, with prescribed sum and upper bound. -/
def Tail : ℕ → ℕ → List ℕ → Prop
  | _, v, [] => v = 0
  | a, v, b :: t => 0 < b ∧ b ≤ a ∧ b ≤ v ∧ Tail b (v-b) t

/-- The first entry records the order d. The list starts just after d. -/
def Profile (n : ℕ) (p : ℕ × List ℕ) : Prop :=
  0 < p.1 ∧ triangle p.1 ≤ n ∧ Tail p.1 (n - triangle p.1) p.2

theorem tail_sum {a v : ℕ} {t : List ℕ} (h : Tail a v t) : t.sum = v := by
  induction t generalizing a v with
  | nil => exact (show v = 0 from h).symm
  | cons b t ih =>
    obtain ⟨_, _, hl, ht⟩ := (show 0 < b ∧ b ≤ a ∧ b ≤ v ∧ Tail b (v-b) t from h)
    rw [List.sum_cons, ih ht, Nat.add_sub_of_le hl]

/-- Enumerate all possible tails. The fuel controls only their length. -/
def tails : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | f+1, a, v+1 =>
    (List.range (min a (v+1))).flatMap fun i =>
      (tails f (i+1) (v-i)).map (List.cons (i+1))

theorem tails_exact {f a v : ℕ} (h : v ≤ f) (t : List ℕ) :
    t ∈ tails f a v ↔ Tail a v t := by
  induction f generalizing a v t with
  | zero =>
    have hv : v = 0 := by omega
    subst v
    cases t <;> simp [tails, Tail]; omega
  | succ f ih =>
    cases v with
    | zero => cases t <;> simp [tails, Tail]; omega
    | succ v =>
      rw [tails, List.mem_flatMap]
      constructor
      · rintro ⟨i, hi, ha⟩
        rw [List.mem_range, Nat.lt_min] at hi
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
        rw [Tail, Nat.succ_sub_succ_eq_sub]
        exact ⟨by omega, by omega, by omega, (ih (by omega) s).mp hs⟩
      · cases t with
        | nil => simp [Tail]
        | cons b t =>
          rw [Tail]
          rintro ⟨hb, ha, hv, ht⟩
          cases b with
          | zero => omega
          | succ i =>
            refine ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨t, ?_, rfl⟩⟩
            apply (ih (by omega) t).mpr
            rwa [Nat.succ_sub_succ_eq_sub] at ht

def profiles (n : ℕ) : List (ℕ × List ℕ) :=
  (List.range n).flatMap fun i =>
    if triangle (i+1) ≤ n then
      (tails n (i+1) (n-triangle (i+1))).map (Prod.mk (i+1))
    else []

/-- Neither direction relies on a precomputed list of partitions. -/
theorem profiles_exact (n : ℕ) (p : ℕ × List ℕ) :
    p ∈ profiles n ↔ Profile n p := by
  rw [profiles, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hi⟩
    split at hi
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      exact ⟨Nat.succ_pos _, by assumption, (tails_exact (Nat.sub_le _ _) t).mp ht⟩
    · contradiction
  · rcases p with ⟨d,t⟩
    simp only [Profile]
    rintro ⟨hd, hs, ht⟩
    cases d with
    | zero => omega
    | succ i =>
      have hi := le_triangle (i+1)
      refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
      rw [ite_eq_left hs, List.mem_map]
      exact ⟨t, (tails_exact (Nat.sub_le _ _) t).mpr ht, rfl⟩

/-- Positive contributions of the tail less all drops, including the final drop to zero. -/
def correction : ℕ → List ℕ → ℤ
  | a, [] => -(a.choose 2 : ℤ)
  | a, b :: t => (b.choose 2 : ℤ) - (a-b).choose 2 + correction b t

/-- The integer maximized in the punctual flag dimension formula. -/
def score (n : ℕ) (p : ℕ × List ℕ) : ℤ :=
  (n : ℤ) - p.1 + (p.1+1).choose 3 + correction p.1 p.2

def Optimum (n : ℕ) (b : ℤ) : Prop :=
  (∀ p, Profile n p → score n p ≤ b) ∧ ∃ p, Profile n p ∧ score n p = b

def check (n : ℕ) (b : ℤ) : Bool :=
  (profiles n).all (fun p => decide (score n p ≤ b)) &&
  (profiles n).any (fun p => decide (score n p = b))

theorem check_iff (n : ℕ) (b : ℤ) : check n b = true ↔ Optimum n b := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    profiles_exact, Optimum]

end Flags

end
end CommutingLifts
