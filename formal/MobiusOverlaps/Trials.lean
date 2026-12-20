import MobiusOverlaps.Prefix

/-! A target may depend on the full prefix seen before its trial.
A trial is counted as a success only on a good prefix. The count
of good trials is common to every target. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts

abbrev Target (A : Type*) (a : ℕ) := ∀ j : ℕ, Word A (a*j) → Word A a

namespace Process

variable {A : Type*} [MeasurableSpace A] (p : Process A)

def available (a : ℕ) (κ : ℝ) (j : ℕ) (x : Path A) :=
  p.good a κ (block 0 (a*j) x)

def score (a : ℕ) (κ : ℝ) : ℕ → Path A → ℕ
  | 0, _ => 0
  | j+1, x => score a κ j x + if p.available a κ j x then 1 else 0

def shortage (a : ℕ) (κ : ℝ) (j : ℕ) (x : Path A) := (j:ℝ) - p.score a κ j x

variable {a : ℕ} (κ : ℝ) (f : Target A a)

def hit (j : ℕ) (x : Path A) :=
  p.available a κ j x ∧ block (a*j) a x = f j (block 0 (a*j) x)

def missed (t : ℕ) (x : Path A) := ∀ j < t, ¬ p.hit κ f j x

def capital (t : ℕ) (x : Path A) : ℝ :=
  if p.missed κ f t x then ((1-κ)⁻¹)^(p.score a κ t x) else 0

theorem score_le (a t : ℕ) (x : Path A) : p.score a κ t x ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [score]
    split <;> omega

theorem score_depends (a t : ℕ) : Depends (a*t) (p.score a κ t) := by
  induction t with
  | zero => exact fun _ _ _ => rfl
  | succ t ih =>
    intro x y h
    have e := shorter_prefix (Nat.mul_le_mul_left a (Nat.le_succ t)) h
    rw [score,score,ih e,available,available,e]

theorem shortage_depends (a t : ℕ) : Depends (a*t) (p.shortage a κ t) := by
  intro x y h
  rw [shortage,shortage,p.score_depends κ a t h]

theorem missed_succ (t : ℕ) (x : Path A) :
    p.missed κ f (t+1) x ↔ p.missed κ f t x ∧ ¬ p.hit κ f t x := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega),h t (by omega)⟩
  · rintro ⟨h,b⟩ j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|e
    · exact b
    · exact h j e

theorem missed_depends (t : ℕ) : Depends (a*t) (p.missed κ f t) := by
  intro x y h
  unfold missed
  apply propext
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have e := shorter_prefix (Nat.mul_le_mul_left a (Nat.le_of_lt hj)) h
  have b : a*j + a ≤ a*t := by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  rw [hit,hit,available,available,e,inside_prefix b h]

theorem capital_depends (t : ℕ) : Depends (a*t) (p.capital κ f t) := by
  intro x y h
  unfold capital
  rw [p.score_depends κ a t h,p.missed_depends κ f t h]

theorem capital_nonneg (hk : κ < 1) (t : ℕ) (x : Path A) : 0 ≤ p.capital κ f t x := by
  have h := sub_pos.mpr hk
  unfold capital
  split <;> positivity

end Process
end MobiusOverlaps.Cuts
