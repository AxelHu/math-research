import PrimeObstruction.Residues

noncomputable section
namespace PrimeObstruction.Integral.Four

open Finset Sum

abbrev Row := Symbol (Fin 4)
abbrev Term := List Row
abbrev Terms := List Term

/-- Give every nonempty word a positive index. The last step of
    the calculation tests the contributions in characteristic two. -/
def digit : Row → ℕ
  | .inl i => i.val
  | .inr j => 4 + j.val

def index : Term → ℕ
  | [] => 0
  | x::u => 1 + digit x + 8 * index u

lemma digit_lt (x : Row) : digit x < 8 := by
  cases x <;> simp only [digit] <;> omega

lemma digit_inj : Function.Injective digit := by
  intro x y h
  cases x <;> cases y <;> simp only [digit, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega

lemma index_inj : Function.Injective index := by
  intro u v
  induction u generalizing v with
  | nil =>
    cases v <;> simp [index]
    omega
  | cons x u ih =>
    cases v with
    | nil => simp [index]
    | cons y v =>
      intro h
      rw [index, index] at h
      have := digit_lt x
      have := digit_lt y
      exact congrArg₂ List.cons (digit_inj (by omega)) (ih (by omega))

def mask : Terms → ℕ
  | [] => 0
  | x::u => (2 ^ index x) ^^^ mask u

lemma mask_formula (F : Term → ZMod 2) (A : Terms) (s : Finset Term)
    (h : ∀ x ∈ A, x ∈ s) :
    (A.map F).sum = ∑ x ∈ s, if (mask A).testBit (index x) then F x else 0 := by
  induction A with
  | nil => simp [mask]
  | cons x u ih =>
    rw [List.map_cons, List.sum_cons, ih (fun i hi => h i (.tail x hi))]
    have he : F x = ∑ y ∈ s, if y = x then F y else 0 := by
      simp [h x List.mem_cons_self]
    rw [he, ← Finset.sum_add_distrib]
    refine sum_congr rfl (fun y _ => ?_)
    rw [mask, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hy : y = x
    · subst y
      cases (mask u).testBit (index x) <;> simp [CharTwo.add_self_eq_zero]
    · cases (mask u).testBit (index y) <;> simp [hy, index_inj.ne (Ne.symm hy)]

lemma zero_of_mask (F : Term → ZMod 2) {A : Terms} (h : mask A = 0) :
    (A.map F).sum = 0 := by
  rw [mask_formula F A A.toFinset (fun _ hx => List.mem_toFinset.mpr hx), h]
  simp

end PrimeObstruction.Integral.Four
