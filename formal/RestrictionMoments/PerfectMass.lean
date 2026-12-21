import RestrictionMoments.WordCover
import FourierEnvelopes.Hermite

/-!
# Exact weight of each perfect matching
-/

namespace RestrictionMoments

noncomputable section
open Finset SemigroupLimits FourierEnvelopes
open scoped Classical

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]
    {k : A → ℤ} {w : A → ℂ} {n : ℕ}

theorem pair_mass_exact (d : A) (p : A → A)
    (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k) (hp : ∀ a, k (p a) = -k a)
    (hs : ∀ a, ‖w (p a)‖ = ‖w a‖) (hw : (∑ a, ‖w a‖^2) = 1/2)
    {e : Finset J} (he : e.card = 2) :
    activeSum d k (fun _ : J => fun a => (‖w a‖ : ℂ)) {e} = (1/2 : ℂ) := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  rw [active_pair d hn _ hij, contraction_inverse hi p hp (fun _ : J => fun a => (‖w a‖ : ℂ)) i j]
  simp_rw [hs, ← sq, ← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, hw]
  norm_num

theorem perfect_weight (d : A) (p : A → A)
    (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k) (hp : ∀ a, k (p a) = -k a)
    (hs : ∀ a, ‖w (p a)‖ = ‖w a‖) (hw : (∑ a, ‖w a‖^2) = 1/2)
    (hj : Fintype.card J = 2*n) {E : Finset (Finset J)}
    (he : E ∈ perfect (univ : Finset J)) :
    familyMass k w E = (1/2 : ℝ)^n := by
  obtain ⟨_,h,ht⟩ := mem_filter.mp he
  have hc := touched_card h
  rw [ht, card_univ, hj] at hc
  have hec : E.card = n := by omega
  let v := fun _ : J => fun a => (‖w a‖ : ℂ)
  have hm : (familyMass k w E : ℂ) = intersection k v E := by
    rw [familyMass, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_prod]
    rfl
  apply Complex.ofReal_injective
  rw [hm, intersection_eq d, pairing_value d k v E h, unpaired, ht,
    show (univ : Finset J) \ univ = ∅ by simp, prod_empty, mul_one]
  have hu (e : Finset J) (he : e ∈ E) : activeSum d k v {e} = (1/2 : ℂ) :=
    pair_mass_exact d p hn hi hp hs hw (h.1 e he)
  rw [prod_congr rfl hu, prod_const, hec]
  norm_num

theorem perfect_mass (d : A) (p : A → A)
    (hn : ∀ a, k a ≠ 0) (hi : Function.Injective k) (hp : ∀ a, k (p a) = -k a)
    (hs : ∀ a, ‖w (p a)‖ = ‖w a‖) (hw : (∑ a, ‖w a‖^2) = 1/2)
    (hj : Fintype.card J = 2*n) :
    (∑ E ∈ perfect (univ : Finset J), familyMass k w E) ≤ pairCost n := by
  have he := perfect_count (univ : Finset J) n (by rw [card_univ, hj])
  rw [sum_congr rfl fun _ h => perfect_weight d p hn hi hp hs hw hj h,
    sum_const, nsmul_eq_mul, ← countPairs_cost n]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)

end
end RestrictionMoments
