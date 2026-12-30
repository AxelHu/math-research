module

public import PriceWitt.Congruence
public import PriceWitt.DigitLocal

/-! Elementary tests of two matching blocks and their effect on the row sums. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

/-- Slot weights are compared as functions on K, including zero. -/
def Fits (K : Type*) [Field K] (p : ℕ) (r : I → ℕ) (k : J → ℕ) (u : I → J) : Prop :=
  ∀ j, ExponentsEq K (∑ i, if u i = j then p ^ r i else 0) (k j)

def term (p : ℕ) (r : I → ℕ) (u : I → J) (x : J → I → K) : K :=
  ∏ i, x (u i) i ^ p ^ r i

def slice (p : ℕ) (r : I → ℕ) (k : J → ℕ) (x : J → I → K) : K :=
  ∑ u : I → J with Fits K p r k u, term p r u x

/-- Row monomial on either endpoint. -/
def endpoint (p : ℕ) (r : Bool → I → ℕ) (b : Bool) (x : Bool × I → K) : K :=
  ∏ i, x (b,i) ^ p ^ r b i

def matching (K : Type*) [Field K] (p : ℕ) (r : Bool → I → ℕ) :
    Submonoid (Bool × I → K) where
  carrier := {x | (∀ w, x w ≠ 0) ∧ endpoint p r true x = endpoint p r false x}
  one_mem' := by simp [endpoint]
  mul_mem' := by
    intro x y hx hy
    have eq (b : Bool) : endpoint p r b (x*y) = endpoint p r b x * endpoint p r b y := by
      simp [endpoint, mul_pow, prod_mul_distrib]
    exact ⟨fun u => mul_ne_zero (hx.1 u) (hy.1 u), by rw [eq, eq, hx.2, hy.2]⟩

def coordinate (K : Type*) [Field K] (p : ℕ) (r : Bool → I → ℕ) (w : Bool × I) :
    matching K p r →* K where
  toFun x := x.val w
  map_one' := rfl
  map_mul' _ _ := rfl

def common (K : Type*) [Field K] (p : ℕ) (r : Bool → I → ℕ) :
    matching K p r →* K where
  toFun x := endpoint p r true x.val
  map_one' := by simp [endpoint]
  map_mul' _ _ := by simp [endpoint, mul_pow, prod_mul_distrib]

omit [Fintype K] hp [CharP K p] in
theorem common_eq (r : Bool → I → ℕ) (x : matching K p r) (b : Bool) :
    common K p r x = endpoint p r b x.val := by
  cases b
  · exact x.property.2
  rfl

omit [Fintype K] hp [CharP K p] in
private theorem pair_eval (b : Bool) (i j : I) (z w : K) (f : Bool × I → ℕ) :
    (∏ t : Bool × I, (if t = (b,i) then z else if t = (!b,j) then w else 1) ^ f t) =
      z ^ f (b,i) * w ^ f (!b,j) := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  cases b <;> simp [ite_pow, prod_ite_eq', mul_comm]

omit [Fintype K] hp [CharP K p] in
private theorem pair_endpoint (b : Bool) (i j : I) (z w : K) (r : Bool → I → ℕ) :
    let v := fun t => if t = (b,i) then z else if t = (!b,j) then w else 1
    endpoint p r b v = z ^ p ^ r b i ∧ endpoint p r (!b) v = w ^ p ^ r (!b) j := by
  cases b <;> simp [endpoint, ite_pow]

/-- If one row is empty, vary it against each row at the other endpoint.
Frobenius is bijective, so the latter row must have the prescribed character.
This avoids choosing generators of the multiplicative group. -/
theorem forced_row {r : Bool → I → ℕ} {k : J → ℕ}
    {e : DigitArray K (Bool × I) J}
    (he : e.Admissible (coordinate K p r) (common K p r) k)
    (b : Bool) (j : I) (hj : e.row (!b,j) = 0) (i : I) (z : K) (hz : z ≠ 0) :
    z ^ e.row (b,i) = z ^ p ^ r b i := by
  obtain ⟨w, hw⟩ := (iterateFrobeniusEquiv K p (r (!b) j)).surjective (z ^ p ^ r b i)
  change w ^ p ^ r (!b) j = z ^ p ^ r b i at hw
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_pos hp.out.pos _).ne'] at hw
    exact pow_ne_zero _ hz hw.symm
  let v := fun t => if t = (b,i) then z else if t = (!b,j) then w else 1
  obtain ⟨hb, hnb⟩ := pair_endpoint b i j z w r
  have hm : v ∈ matching K p r := by
    refine ⟨fun t => ?_, ?_⟩
    · unfold v
      split
      · exact hz
      split
      · exact hw0
      exact one_ne_zero
    have h : endpoint p r b v = endpoint p r (!b) v := hb.trans (hw.symm.trans hnb.symm)
    cases b
    · exact h.symm
    exact h
  have h := he.1 ⟨v,hm⟩
  rw [common_eq r _ b] at h
  change (∏ t, v t ^ e.row t) = endpoint p r b v at h
  rw [show endpoint p r b v = z ^ p ^ r b i from hb] at h
  unfold v at h
  rw [pair_eval, hj, pow_zero, mul_one] at h
  exact h

theorem atom_bound (ha : 2 ≤ a) {j : ℕ} (hj : j < a) : p^j < p^a-1 := by
  by_cases h : j = 0
  · have h₁ : 2^2 ≤ p^a :=
      (Nat.pow_le_pow_left hp.out.two_le 2).trans (Nat.pow_le_pow_right hp.out.pos ha)
    rw [h, pow_zero]
    omega
  have h₁ : p ≤ p^j := by
    simpa using Nat.pow_le_pow_right hp.out.pos (show 1 ≤ j by omega)
  have h₂ : p^j * 2 ≤ p^a := calc
    _ ≤ p^j * p := Nat.mul_le_mul_left _ hp.out.two_le
    _ = p^(j+1) := (pow_succ _ _).symm
    _ ≤ p^a := Nat.pow_le_pow_right hp.out.pos hj
  have hp2 := hp.out.two_le
  omega

omit [CharP K p] hp in
theorem small_character {n m : ℕ} (hn : n < Fintype.card K)
    (hm : 0 < m) (hmm : m < Fintype.card K-1)
    (h : ∀ z : K, z ≠ 0 → z ^ n = z ^ m) : n = m := by
  have he : ExponentsEq K (n + (Fintype.card K - 1)) m := by
    intro z
    by_cases hz : z = 0
    · rw [hz, zero_pow (by omega : n+(Fintype.card K - 1) ≠ 0), zero_pow hm.ne']
    rw [pow_add, FiniteField.pow_card_sub_one_eq_one _ hz, mul_one, h z hz]
  have hm' := he.modEq
  rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hmm] at hm'
  by_cases ht : n = Fintype.card K - 1
  · rw [ht, Nat.mod_self] at hm'
    omega
  rwa [Nat.mod_eq_of_lt (show n < Fintype.card K - 1 by omega)] at hm'

@[simp] theorem digit_zero (p a : ℕ) : digitWeight p a 0 = 0 := by
  simp [digitWeight]

theorem digit_zero_iff {n : ℕ} (hn : n < p ^ a) :
    digitWeight p a n = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun he => by rw [he, digit_zero]⟩
  induction a generalizing n with
  | zero => simpa using hn
  | succ a ih =>
    rw [digitWeight_succ] at h
    have ht : n/p = 0 := ih (by
      rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]; exact hn) (by omega)
    rw [← Nat.mod_add_div n p, ht, mul_zero]
    omega

theorem digit_atom {j : ℕ} (hj : j < a) : digitWeight p a (p^j) = 1 := by
  induction a generalizing j with
  | zero => omega
  | succ a ih =>
    rw [digitWeight_succ]
    cases j with
    | zero =>
      rw [pow_zero, Nat.mod_eq_of_lt hp.out.one_lt, Nat.div_eq_of_lt hp.out.one_lt, digit_zero]
    | succ j =>
      rw [pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos, zero_add]
      exact ih (by omega)

end PhasePrices.Witt.Path
