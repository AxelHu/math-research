module

public import FourAlgebra.Results

@[expose] public section

/-!
# The standard alternating matrix and the counting interface
-/

namespace FourAlgebra

open Matrix

variable {n m : ℕ}

/-- Permute each basis vector to its symplectic partner. -/
def partner (e : Fin n ≃ Side × Fin m) (i : Fin n) : Fin n :=
  e.symm ((Equiv.swap 0 1) (e i).1, (e i).2)

theorem partner_twice (e : Fin n ≃ Side × Fin m) (i : Fin n) :
    partner e (partner e i) = i := by simp [partner]

theorem partner_sign (e : Fin n ≃ Side × Fin m) (i : Fin n) :
    sign (e (partner e i)).1 = -sign (e i).1 := by
  simp only [partner, Equiv.apply_symm_apply]
  generalize (e i).1 = a
  fin_cases a <;> simp [sign]

def standard (e : Fin n ≃ Side × Fin m) : Mat n :=
  Matrix.of fun i j => if partner e i = j then sign (e i).1 else 0

theorem standard_skew (e : Fin n ≃ Side × Fin m) :
    (standard e)ᵀ = -standard e := by
  ext i j
  by_cases h : partner e i = j
  · subst j
    simp [standard, partner_twice, partner_sign]
  · have he : partner e j ≠ i := by
      intro hj
      exact h (hj ▸ partner_twice e j)
    simp [standard, h, he]

theorem standard_square (e : Fin n ≃ Side × Fin m) :
    standard e * standard e = -1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (partner e i)]
  · simp only [standard, Matrix.of_apply, ite_true, partner_twice, partner_sign,
      Matrix.neg_apply, Matrix.one_apply]
    by_cases h : i = j
    · simp [h, sign_mul]
    · simp [h]
  · intro k _ hk
    simp [standard, Ne.symm hk]
  · simp

theorem binary_neg (A : Mat n) : binary (-A) = binary A := by
  ext i j
  simp only [binary, Matrix.map_apply, Matrix.neg_apply, map_neg]
  generalize Int.castRingHom (ZMod 2) (A i j) = a
  revert a
  decide

theorem binary_standard_symmetric (e : Fin n ≃ Side × Fin m) :
    (binary (standard e))ᵀ = binary (standard e) := by
  rw [← binary_transpose, standard_skew, binary_neg]

theorem binary_standard_unit (e : Fin n ≃ Side × Fin m) :
    IsUnit (binary (standard e)) := by
  have he : binary (standard e) * binary (standard e) = 1 := by
    rw [← binary_mul, standard_square, binary_neg, binary_one]
  exact Units.isUnit (⟨_, _, he, he⟩ : (Bin n)ˣ)

/-- This hypothesis is the only input from the binary counting argument.
Its type is designed to accept the theorem with four explicit inputs. -/
def TripleCount : Prop :=
  ∀ {n : ℕ}, 32 ≤ n → 32 ∣ n → ∀ H : Bin n, IsUnit H → Hᵀ = H →
    ∃ A B C : Bin n, HardTriple H A B C

/-- Starting just from the binary triple count, obtain the two alternating
forms and the separation of all polarizations on the specified groups. -/
theorem from_count (count : TripleCount) {k : ℕ} (hk : 0 < k) :
    ∃ (H : Mat (1024*k)) (M : Operator (1024*k)), GoodPair H M k := by
  let e : Fin (1024*k) ≃ Side × Fin (512*k) :=
    (finCongr (show 1024*k = 2 * (512*k) by omega)).trans finProdFinEquiv.symm
  have hc := count (n := 1024*k) (by omega) (by omega) (binary (standard e))
    (binary_standard_unit e) (binary_standard_symmetric e)
  obtain ⟨_, M, _, hm⟩ := existence (standard_skew e) (standard_square e) hc
  exact ⟨standard e, M, hm⟩

end FourAlgebra
