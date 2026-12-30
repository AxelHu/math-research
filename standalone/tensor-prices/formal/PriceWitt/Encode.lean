module

public import PriceWitt.Matching

/-! From endpoint assignments to bounded exponent arrays. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

variable {r : Bool → I → ℕ} {k : J → ℕ}

/-- Place exactly one digit in each row of the active block. -/
def encode (hr : ∀ b i, p ^ r b i < Fintype.card K) (b : Bool) (u : I → J) :
    DigitArray K (Bool × I) J :=
  fun t => if t.1.1 = b ∧ u t.1.2 = t.2 then ⟨p ^ r b t.1.2, hr b t.1.2⟩ else 0

variable (hr : ∀ b i, p ^ r b i < Fintype.card K) (b : Bool) (u : I → J)

omit hp [CharP K p] [Fintype I] in
theorem encode_row (b' : Bool) (i : I) :
    (encode hr b u).row (b',i) = if b' = b then p ^ r b i else 0 := by
  by_cases h : b' = b <;> simp [DigitArray.row, encode, h, apply_ite Fin.val]

omit hp [CharP K p] [Fintype J] in
theorem encode_column (j : J) :
    (encode hr b u).column j = ∑ i, if u i = j then p ^ r b i else 0 := by
  rw [DigitArray.column, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [encode, apply_ite Fin.val]

omit hp [CharP K p] in
theorem encode_admissible :
    (encode hr b u).Admissible (coordinate K p r) (common K p r) k ↔ Fits K p (r b) k u := by
  rw [DigitArray.Admissible, and_iff_right_of_imp]
  · simp only [encode_column, Fits]
  intro _ x
  rw [common_eq r x b, Fintype.prod_prod_type, Fintype.prod_bool]
  cases b <;> simp [encode_row, coordinate, endpoint]

omit hp [CharP K p] in
theorem encode_value (x : J → Bool × I → K) :
    (encode hr b u).value x = term p (r b) u (fun j i => x j (b,i)) := by
  rw [DigitArray.value, Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_bool]
  cases b <;> simp [term, encode, apply_ite Fin.val, pow_ite]

omit [CharP K p] in
theorem encode_length (hr' : ∀ b i, r b i < a) :
    (encode hr b u).length p a = Fintype.card I := by
  rw [DigitArray.length, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [encode, apply_ite Fin.val, apply_ite (digitWeight p a), digit_atom (hr' _ _)]

omit [CharP K p] hp [Fintype I] [Fintype J] in
theorem encode_entries (t : (Bool × I) × J) :
    (encode hr b u t).val = 0 ∨ ∃ j : ℕ, (encode hr b u t).val = p ^ j := by
  unfold encode
  split
  · exact Or.inr ⟨_, rfl⟩
  exact Or.inl rfl

omit [CharP K p] [Fintype I] [Fintype J] in
theorem encode_injective [Nonempty I] :
    Function.Injective (fun z : Bool × (I → J) => encode hr z.1 z.2) := by
  rintro ⟨b,u⟩ ⟨b',v⟩ h
  have eq (i : I) : b = b' ∧ v i = u i := by
    by_contra hn
    have hh := congrArg (fun e => (e ((b,i),u i) : Fin (Fintype.card K)).val) h
    simp [encode, hn, hp.out.ne_zero] at hh
  exact Prod.ext (eq (Classical.arbitrary I)).1 (funext fun i => (eq i).2.symm)

end PhasePrices.Witt.Path
