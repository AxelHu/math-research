import EarlySaturation

/-! Reader entry points for the finite part of Preprint #248.
The random allocation, asymptotic bounds and covering arguments are in the manuscript. -/

namespace EarlySaturation.Statement
open EarlySaturation

theorem both_pulses (outputs : List Cell) :
    -1 ≤ (total outputs).first ∧ (total outputs).first ≤ 1 ∧
    -1 ≤ (total outputs).second ∧ (total outputs).second ≤ 1 :=
  pulse_coefficients outputs

theorem recover_displacements (xs ys : List Cell)
    (hx : (total xs).energy ≠ 0) (hy : (total ys).energy ≠ 0)
    (h : xs.map color = ys.map color) : xs = ys :=
  tensor_color_separates xs ys hx hy h

theorem update (r : Role) (used offered take : Bool)
    (hr : r = Role.helper → used = false)
    (ht : take = true → offered = true ∧ used = false) :
    Legal (presetA r offered - chargeOne r take) (storeOne r used take) ∧
    Legal (presetA r offered - chargeTwo r take) (storeTwo r used take) ∧
    storeOne r used take - presetOne r + boundary r used = chargeOne r take ∧
    storeTwo r used take - presetTwo r +
      (storeOne r used take - presetOne r) = chargeTwo r take ∧
    storeTwo r used take - presetTwo r = boundary r (nextUsed r used take) :=
  slot_certificate r used offered take hr ht

theorem equal_observation (I E : Finset ℕ) (x : ℝ)
    (a c prev a₀ c₀ prev₀ ξ : ℕ → ℝ)
    (delta : ∀ i, ξ i = c i + prev i - (c₀ i + prev₀ i))
    (comp : ∀ i, a i = a₀ i - hits I E ξ i)
    (fits : ∀ i ∈ I, ξ i ≠ 0 → ∀ e ∈ E, i + e ∈ I) :
    value I x a + (∑ e ∈ E, x ^ e) * (value I x c + value I x prev)
      = value I x a₀ + (∑ e ∈ E, x ^ e) * (value I x c₀ + value I x prev₀) :=
  exact_observation I E x a c prev a₀ c₀ prev₀ ξ delta comp fits

theorem visible_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Bool)) (V : Finset (ι → ℕ × ℕ))
    (contains : ∀ p ∈ S, ∀ raw : ι → Fin 3, (fun i => tag (p i) (raw i)) ∈ V) :
    S.card * 5 ^ Fintype.card ι ≤ V.card * 2 ^ Fintype.card ι :=
  visible_count S V contains

#print axioms both_pulses
#print axioms recover_displacements
#print axioms update
#print axioms equal_observation
#print axioms visible_rows

end EarlySaturation.Statement
