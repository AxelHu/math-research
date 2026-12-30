module

public import OrderedFibers.Fiber

@[expose] public section

/-!
# Independent sign tests

The product of random signs attached to (player, answer) pairs gives
an orthogonal family indexed by complete answer tuples. We sum over
the whole finite sign space. No probability assumption is involved.
-/

noncomputable section
open scoped ComplexConjugate
namespace OrderedPhases.Power.Fibers

variable {J D : Type} [DecidableEq D]

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_norm (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

def toggle (a : D) : (D → Bool) ≃ (D → Bool) where
  toFun σ := fun b => if b = a then !(σ b) else σ b
  invFun σ := fun b => if b = a then !(σ b) else σ b
  left_inv σ := by funext b; by_cases h : b = a <;> simp [h]
  right_inv σ := by funext b; by_cases h : b = a <;> simp [h]

variable [Fintype D]

theorem cancel_sign {a b : D} (h : a ≠ b) :
    ∑ σ : D → Bool, sign (σ a) * conj (sign (σ b)) = 0 := by
  let f := fun σ : D → Bool => sign (σ a) * conj (sign (σ b))
  have e : ∑ σ, f σ = ∑ σ, - f σ := by
    apply Fintype.sum_equiv (toggle a)
    intro σ
    cases hh : σ a <;> simp [f, sign, toggle, hh, Ne.symm h]
  rw [Finset.sum_neg_distrib] at e
  have hz : 2 * ∑ σ, f σ = 0 := by rwa [two_mul, ← eq_neg_iff_add_eq_zero]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

variable [Fintype J] [DecidableEq J]

abbrev Probe (J D : Type) := J → D → Bool

def weight (σ : Probe J D) (d : J → D) := ∏ j, sign (σ j (d j))

theorem orthogonal (a b : J → D) :
    ∑ σ : Probe J D, weight σ a * conj (weight σ b) =
      if a = b then (Fintype.card (Probe J D) : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    have he (σ : Probe J D) : ‖weight σ a‖ = 1 := by simp [weight, norm_prod, sign_norm]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
  rw [ite_eq_right h]
  have hn : ¬ ∀ j, a j = b j := mt funext h
  obtain ⟨j, hj⟩ := not_forall.mp hn
  simp only [weight, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (s : D → Bool) => sign (s (a k)) * conj (sign (s (b k))))]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (cancel_sign hj)

def transform (A : (J → D) → ℂ) (σ : Probe J D) : ℂ :=
  ∑ d, A d * weight σ d

theorem parseval (A : (J → D) → ℂ) :
    ∑ σ : Probe J D, ‖transform A σ‖^2 =
      (Fintype.card (Probe J D) : ℝ) * ∑ d, ‖A d‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have cross (a b : J → D) :
      ∑ σ : Probe J D, A a * weight σ a * conj (A b * weight σ b) =
        A a * conj (A b) * (if a = b then (Fintype.card (Probe J D) : ℂ) else 0) := by
    rw [← orthogonal, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [map_mul]
    ring
  simp only [transform, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [cross, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end OrderedPhases.Power.Fibers
