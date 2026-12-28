module
public import CommutingLifts.CumulantsSchur

/-!
# Positive integer polynomials after clearing the exact denominator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

variable {R S : Type*} [AddCommGroup R] [AddCommGroup S]
    (a : Fin n → ℕ) (f : (V → Fin n) → R)

theorem map_extract (g : R →+ S) :
    g (extract a f) = extract a (fun u => g (f u)) := by
  unfold extract
  rw [map_sum]
  apply sum_congr rfl
  intro σ _
  rw [map_zsmul]
  unfold readout
  split
  · rfl
  · rw [map_zero]

theorem sum_extract {J : Type*} (s : Finset J) (g : J → (V → Fin n) → R) :
    extract a (fun u => ∑ j ∈ s, g j u) = ∑ j ∈ s, extract a (g j) := by
  unfold extract
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro σ _
  rw [← smul_sum]
  unfold readout
  split
  · rfl
  · simp

open Polynomial

theorem natural (p : ℤ[X]) (hp : ∀ d, 0 ≤ p.coeff d) :
    ∃ q : ℕ[X], q.map (Nat.castRingHom ℤ) = p := by
  refine ⟨∑ i ∈ range (p.natDegree+1), C (p.coeff i).toNat * X^i,?_⟩
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ p.as_sum_range_C_mul_X_pow.symm
  apply sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  change C (↑(p.coeff i).toNat : ℤ) * X^i = _
  rw [Int.toNat_of_nonneg (hp i)]

def Positive (s : ℕ) (p : ℤ[X]) : Prop :=
  ∃ q : ℕ[X], (X-1)^s * q.map (Nat.castRingHom ℤ) = p

theorem positive_sum {J : Type*} {s : ℕ} (t : Finset J) (p : J → ℤ[X])
    (h : ∀ j, Positive s (p j)) : Positive s (∑ j ∈ t, p j) := by
  unfold Positive at *
  choose q hq using h
  refine ⟨∑ j ∈ t, q j,?_⟩
  rw [Polynomial.map_sum,mul_sum]
  exact sum_congr rfl fun j _ => hq j

end Alternant

end Cumulants

end
end CommutingLifts
