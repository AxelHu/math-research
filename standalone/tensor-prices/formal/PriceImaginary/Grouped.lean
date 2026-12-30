module
public import PriceImaginary.Moment

/-!
# Product phases and grouped permutation moments

Work directly with the basis expansion of the contraction. A compatible
pair consists of the words on the nonconjugated and conjugated sides,
respectively. A grouped letter consists of n letters, one from each
tensor factor, and the same two permutations act on the whole letter.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Finset Complex
open scoped ComplexConjugate

variable {J K H V : Type*}

/-- The contribution from one compatible pair of lists. -/
noncomputable def contribution [Fintype H] (f : V → ℂ)
    (x : (H → V) × (H → V)) : ℂ :=
  (∏ i, f (x.1 i)) * conj (∏ i, f (x.2 i))

/-- The unnormalized contraction in matched-table coordinates. -/
noncomputable def contraction [Fintype H] [Finite V] (L : J → V → K)
    (π τ : J → Equiv.Perm H) (f : V → ℂ) : ℂ := by
  classical
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  exact ∑ x : {x // Compatible L π τ x}, contribution f x.val

/-- At each party, n copies form a single local letter. -/
def grouped (n : ℕ) (L : J → V → K) (j : J) (x : Fin n → V) (a : Fin n) : K := L j (x a)

noncomputable def productPhase (n : ℕ) (f : V → ℂ) (x : Fin n → V) : ℂ :=
  ∏ a, f (x a)

/-- Compatibility splits independently in each copy. -/
def assemble (n : ℕ) (L : J → V → K) (π τ : J → Equiv.Perm H) :
    (Fin n → {x // Compatible L π τ x}) ≃ {x // Compatible (grouped n L) π τ x} where
  toFun x := ⟨(fun i a => (x a).val.1 i, fun i a => (x a).val.2 i),
    fun j i => ⟨funext fun a => ((x a).property j i).1,
      funext fun a => ((x a).property j i).2⟩⟩
  invFun x a := ⟨(fun i => x.val.1 i a, fun i => x.val.2 i a),
    fun j i => ⟨congrFun (x.property j i).1 a, congrFun (x.property j i).2 a⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype H] (L : J → V → K) (π τ : J → Equiv.Perm H)

section

variable [Finite V]

theorem contraction_grouped (n : ℕ) (f : V → ℂ) :
    contraction (grouped n L) π τ (productPhase n f) = contraction L π τ f ^ n := by
  classical
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  let : Fintype {x // Compatible (grouped n L) π τ x} := Fintype.ofFinite _
  have he (z : ℂ) : z ^ n = ∏ _a : Fin n, z := by simp
  unfold contraction
  rw [← (assemble n L π τ).sum_comp, he, Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  change ((∏ i, ∏ a, f ((x a).val.1 i)) * conj (∏ i, ∏ a, f ((x a).val.2 i))) = _
  rw [prod_comm, prod_comm (f := fun i a => f ((x a).val.2 i)), map_prod, ← prod_mul_distrib]
  rfl

private theorem phase_sum {z : ℂ} (hz : z ≠ 0) (a : H → ℤ) :
    ∏ i, z ^ a i = z ^ ∑ i, a i := by
  classical
  suffices ∀ s : Finset H, ∏ i ∈ s, z ^ a i = z ^ ∑ i ∈ s, a i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hz]

theorem contraction_phase (hit : V → ℤ) {z : ℂ}
    (hz : z ≠ 0) (hu : conj z = z⁻¹) :
    contraction L π τ (fun x => z ^ hit x) = moment L π τ hit z := by
  classical
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  unfold contraction moment
  refine sum_congr rfl fun x _ => ?_
  rw [contribution, phase_sum hz, phase_sum hz, map_zpow₀, hu, inv_zpow, imbalance,
    zpow_sub₀ hz, div_eq_mul_inv]

end

/-- Grouped normalized moments of the actual phase, as a pair of finite
products summed over lists of grouped words. -/
noncomputable def testValue [Fintype V] (f : V → ℂ) (n : ℕ) : ℂ :=
  contraction (grouped n L) π τ (productPhase n f) /
    (Fintype.card V : ℂ) ^ (n * Fintype.card H)


variable [Fintype V] (hit : V → ℤ)

theorem test_pos (n : ℕ) :
    testValue L π τ (fun x => I ^ hit x) n =
      moment L π τ hit I ^ n / (Fintype.card V : ℂ) ^ (n * Fintype.card H) := by
  rw [testValue, contraction_grouped, contraction_phase _ _ _ _ I_ne_zero (by rw [conj_I, inv_I])]

theorem test_neg (n : ℕ) :
    testValue L π τ (fun x => conj (I ^ hit x)) n =
      moment L π τ hit (-I) ^ n / (Fintype.card V : ℂ) ^ (n * Fintype.card H) := by
  simp only [map_zpow₀, conj_I]
  rw [testValue, contraction_grouped,
    contraction_phase _ _ _ _ (neg_ne_zero.mpr I_ne_zero) (by rw [map_neg, inv_neg, conj_I, inv_I])]

theorem test_norm (n : ℕ) :
    ‖testValue L π τ (fun x => I ^ hit x) n‖ =
      ‖testValue L π τ (fun x => conj (I ^ hit x)) n‖ := by
  rw [test_pos, test_neg, norm_div, norm_div, moment_norm]

theorem test_eq_iff [Nonempty V] (n : ℕ) :
    testValue L π τ (fun x => I ^ hit x) n =
      testValue L π τ (fun x => conj (I ^ hit x)) n ↔
    moment L π τ hit I ^ n = moment L π τ hit (-I) ^ n := by
  have hc : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [test_pos, test_neg, div_left_inj₀ (pow_ne_zero _ hc)]

end PhasePrices.Imaginary
