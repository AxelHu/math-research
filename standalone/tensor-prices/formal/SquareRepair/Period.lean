module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From a uniform subtraction law to an exact set of limiting powers

The family of losses can be indexed by any type. Different pairs of
powers are allowed different constants, independent of that index.
-/
namespace PhasePrices.SquareRepair

variable {I : Type*}

/-- A homogeneous family with a possibly inhomogeneous subtraction bound. -/
structure PowerBounds (L : I → ℕ → ℝ) : Prop where
  nonneg : ∀ x m, 0 ≤ L x m
  zero : ∀ x, L x 0 = 0
  add : ∀ x m n, L x (m+n) ≤ L x m + L x n
  sub : ∀ a b : ℕ, 0 < b → b < a →
    ∃ C : ℝ, 0 < C ∧ ∀ x, L x (a-b) ≤ C * (L x a + L x b)

variable {L : I → ℕ → ℝ}

theorem PowerBounds.gcd_bound (H : PowerBounds L) (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, L x (Nat.gcd a b) ≤ C * (L x a + L x b) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨1, by norm_num, fun x => by simp [H.zero]⟩
  by_cases hb : b = 0
  · subst b
    exact ⟨1, by norm_num, fun x => by simp [H.zero]⟩
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨C, hc, hC⟩ := H.sub b a (Nat.pos_of_ne_zero ha) h
    obtain ⟨D, hd, hD⟩ := H.gcd_bound a (b - a)
    refine ⟨D * (1+C), by positivity, fun x => ?_⟩
    have hs := hD x
    rw [Nat.gcd_sub_self_right h.le] at hs
    refine hs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [H.nonneg x b, hC x]) hd.le
  · subst b
    refine ⟨1, by norm_num, fun x => ?_⟩
    simpa using H.nonneg x a
  · obtain ⟨C, hc, hC⟩ := H.sub a b (Nat.pos_of_ne_zero hb) h
    obtain ⟨D, hd, hD⟩ := H.gcd_bound (a - b) b
    refine ⟨D * (1+C), by positivity, fun x => ?_⟩
    have hs := hD x
    rw [Nat.gcd_sub_self_left h.le] at hs
    refine hs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [H.nonneg x a, hC x]) hd.le
termination_by a+b
decreasing_by all_goals omega

theorem PowerBounds.multiple (H : PowerBounds L) (x : I) (m n : ℕ) :
    L x (m * n) ≤ n * L x m := by
  induction n with
  | zero => simp [H.zero]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul]
    exact (H.add x _ _).trans (add_le_add_left ih _)

theorem PowerBounds.dvd (H : PowerBounds L) (x : I) {a b : ℕ}
    (ha : 0 < a) (h : a ∣ b) : L x b ≤ b * L x a := by
  obtain ⟨k, rfl⟩ := h
  refine (H.multiple x a k).trans ?_
  have hle : k ≤ a * k := Nat.le_mul_of_pos_left k ha
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (H.nonneg _ _)

theorem PowerBounds.gcd_reverse (H : PowerBounds L) (x : I) (a b : ℕ) (ha : 0 < a) :
    L x a + L x b ≤ ((a : ℝ) + b) * L x (Nat.gcd a b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  rw [add_mul]
  exact add_le_add (H.dvd x hg (Nat.gcd_dvd_left a b)) (H.dvd x hg (Nat.gcd_dvd_right a b))

/-- For nonnegative losses this is convergence to zero. -/
def vanishes (l : ℕ → ℕ → ℝ) (a : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, l n a < ε

variable {l : ℕ → ℕ → ℝ}

theorem PowerBounds.vanishes_gcd (H : PowerBounds l) {a b : ℕ}
    (ha : vanishes l a) (hb : vanishes l b) : vanishes l (Nat.gcd a b) := by
  obtain ⟨C, hc, hC⟩ := H.gcd_bound a b
  intro ε he
  obtain ⟨N, hN⟩ := ha (ε / C / 2) (by positivity)
  obtain ⟨M, hM⟩ := hb (ε / C / 2) (by positivity)
  refine ⟨max N M, fun n hn => (hC n).trans_lt ?_⟩
  rw [mul_comm, ← lt_div_iff₀ hc]
  exact (add_lt_add (hN n (le_trans (le_max_left _ _) hn))
    (hM n (le_trans (le_max_right _ _) hn))).trans_eq (add_halves _)

theorem PowerBounds.vanishes_multiple (H : PowerBounds l) {a b : ℕ}
    (ha : vanishes l a) (h : a ∣ b) : vanishes l b := by
  obtain ⟨k, rfl⟩ := h
  intro ε he
  obtain ⟨N, hN⟩ := ha (ε / (k + 1 : ℝ)) (by positivity)
  refine ⟨N, fun n hn => (H.multiple n a k).trans_lt ?_⟩
  have hx := (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp (hN n hn)
  nlinarith only [hx, H.nonneg n a]

/-- Either no positive power vanishes or all and only multiples of
one positive integer do. No finiteness of the family is assumed. -/
theorem PowerBounds.period (H : PowerBounds l) :
    (∀ a : ℕ, 0 < a → ¬ vanishes l a) ∨
      ∃ q : ℕ, 0 < q ∧ ∀ a : ℕ, vanishes l a ↔ q ∣ a := by
  classical
  by_cases h : ∃ a : ℕ, 0 < a ∧ vanishes l a
  · obtain ⟨hq, hz⟩ := Nat.find_spec h
    refine Or.inr ⟨Nat.find h, hq, fun a =>
      ⟨fun ha => ?_, fun hdiv => H.vanishes_multiple hz hdiv⟩⟩
    have hg : Nat.find h ≤ Nat.gcd (Nat.find h) a :=
      Nat.find_min' h ⟨Nat.gcd_pos_of_pos_left a hq, H.vanishes_gcd hz ha⟩
    have he := le_antisymm hg (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _))
    exact he.symm ▸ Nat.gcd_dvd_right (Nat.find h) a
  exact Or.inl fun a ha hv => h ⟨a,ha,hv⟩

end PhasePrices.SquareRepair
