module
public import CommutingLifts.WittExtension

/-!
# Standard Jordan lifts and a character extension theorem
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open Matrix Multiplier Tensor

section

variable {K : Type*} [CommRing K] [CharP K 2] {n : ℕ}

/-- A standard Jordan matrix, with cuts anywhere on the superdiagonal.
The edge from coordinate i+1 to coordinate i is present if s i holds. -/
def jordan (K : Type*) [CommRing K] (n : ℕ) (s : ℕ → Bool) :
    Matrix (Fin n) (Fin n) (WTwo 2 K) :=
  Matrix.of fun i j => if i.val + 1 = j.val ∧ s i.val then 1 else 0

omit [CharP K 2] in
lemma jordan_entry (s : ℕ → Bool) (i j : Fin n) :
    first (jordan K n s) i j = if i.val+1 = j.val ∧ s i.val then 1 else 0 := by
  change residue 2 K (if i.val+1 = j.val ∧ s i.val then 1 else 0) = _
  split <;> simp

omit [CharP K 2] in
lemma jordan_snd (s : ℕ → Bool) : snd (jordan K n s) = 0 := by
  ext i j
  simp only [snd,Matrix.map_apply,jordan,of_apply,Matrix.zero_apply]
  split <;> simp [second_zero,second_one]

omit [CharP K 2] in
theorem jordan_chosen (s : ℕ → Bool) :
    Chosen (first (jordan K n s)) (snd (jordan K n s)) := by
  rw [jordan_snd]
  apply chosen_zero
  · ext a b
    have ha : a.val.1.val < a.val.2.val := Sign.mem_lt.mp a.property
    have hb : b.val.1.val < b.val.2.val := Sign.mem_lt.mp b.property
    simp only [R,of_apply,jordan_entry,Matrix.zero_apply]
    split_ifs with h1 h2 <;> first | exact mul_zero _ | exact zero_mul _ | omega
  · ext a j
    have ha : a.val.1.val < a.val.2.val := Sign.mem_lt.mp a.property
    simp only [Q,of_apply,jordan_entry,Matrix.zero_apply]
    split_ifs with h1 h2 <;> first | exact mul_zero _ | exact zero_mul _ | omega

omit [CharP K 2] in
theorem jordan_sq {s : ℕ → Bool} (h : ∀ i, s i = true → s (i+1) = false) :
    first (jordan K n s) * first (jordan K n s) = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [jordan_entry,jordan_entry]
  split_ifs with h1 h2
  · have he := h _ h1.2
    rw [h1.1,h2.2] at he
    contradiction
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

end

variable {K μ : Type*} [Field K] [CharP K 2] [CommGroup μ] {n : ℕ}

/-- Every functional given by X extends above its coadjoint stabilizer for
standard Jordan blocks of sizes one and two. No choice of witnesses or
correction formula is present in this statement. -/
theorem extend_jordan (χ : TraceData K μ) {s : ℕ → Bool}
    (h : ∀ i, s i = true → s (i+1) = false) (X : Matrix (Fin n) (Fin n) K) :
    ∃ φ : stabilizer (jordan K n s) X →* μ,
      ∀ g Y, g.val.val = deep Y → φ g = χ.psi (trace (X * first Y)) := by
  exact ⟨extension χ X (jordan_sq h) (jordan_chosen _),
    fun g _ he => extension_kernel χ (jordan_sq h) (jordan_chosen _) g he⟩

end WittCoordinates

end
end CommutingLifts
