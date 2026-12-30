module
public import PriceImaginary.Grouped
public import PriceImaginary.AllAffine
public import PriceImaginary.RootFamily

/-!
# Arbitrarily late observation of a fourth-root phase and its conjugate

The main results are 'affine_family' and 'roots_family'. They use
normalized contraction sums on the grouped alphabets and the actual
products of the phases. The permutations of the two occurrences of
each readout are independent. The distinguishing test happens to use
identical permutations and does not depend on the number of copies.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Complex
open scoped ComplexConjugate Roots Affine

variable {J K V : Type*} {k : ℕ}

/-- Absolute values agree in every degree. Below k the full complex
numbers agree as well. One common order-k test separates every power. -/
def FirstAt [Fintype V] (L : J → V → K) (f : V → ℂ) (k : ℕ) : Prop :=
  ∃ π : J → Equiv.Perm (Fin k), ∀ n : ℕ, 0 < n →
    (∀ h : ℕ, ∀ σ τ : J → Equiv.Perm (Fin h),
      ‖testValue L σ τ f n‖ = ‖testValue L σ τ (fun x => conj (f x)) n‖) ∧
    (∀ h : ℕ, h < k → ∀ σ τ : J → Equiv.Perm (Fin h),
      testValue L σ τ f n = testValue L σ τ (fun x => conj (f x)) n) ∧
    testValue L π π f n ≠ testValue L π π (fun x => conj (f x)) n

theorem firstAt_of_moments [Fintype V] [Nonempty V] (L : J → V → K) (hit : V → ℤ)
    (h : ∃ π : J → Equiv.Perm (Fin k), ∀ n : ℕ, 0 < n →
      (∀ h : ℕ, h < k → ∀ σ τ : J → Equiv.Perm (Fin h),
        moment L σ τ hit I ^ n = moment L σ τ hit (-I) ^ n) ∧
      moment L π π hit I ^ n ≠ moment L π π hit (-I) ^ n) :
    FirstAt L (fun x => I ^ hit x) k := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨π, fun n hn => ?_⟩
  obtain ⟨hlo,hhi⟩ := hπ n hn
  exact ⟨fun _ σ τ => test_norm L σ τ hit n,
    fun t ht σ τ => (test_eq_iff L σ τ hit n).mpr (hlo t ht σ τ),
    fun he => hhi ((test_eq_iff L π π hit n).mp he)⟩

variable [Field K] [Fintype K]

/-- All finite fields, any prescribed nonsquare, including the
exceptional case q = 5. The alphabet consists of all polynomials
of degree at most 2s. -/
theorem affine_family {s : ℕ} {D : K} (hD : ¬ IsSquare D)
    (hsize : Fintype.card K + 1 = 2*(s*k)) (hk : 3 ≤ k) :
    FirstAt (letters Affine.readout) (fun x => I ^ lineHit (Affine.line D s) x) k :=
  firstAt_of_moments _ _ (Affine.first hD hsize hk)

/-- The evaluation group has order 2k. The alphabet consists of
coefficient triples, with the multiples of T marked. -/
theorem roots_family (hk : 3 ≤ k) (hd : 2*k ∣ Fintype.card K - 1) :
    FirstAt (letters (Roots.evaluations (k := 2*k))) (fun x => I ^ lineHit (Roots.line K) x) k := by
  classical
  obtain ⟨π,hπ⟩ := Roots.first_k hk hd
  obtain ⟨r,hr⟩ := Roots.exists_primitive hd
  let : NeZero k := ⟨by omega⟩
  have hkr : IsPrimitiveRoot (r ^ 2) k := hr.pow (by omega) rfl
  let e : Roots.GroupOf K k ≃ Fin k := Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card.symm.trans hkr.card_rootsOfUnity)
  refine firstAt_of_moments _ _ ⟨rename e π, fun n hn => ?_⟩
  rw [moment_rename, moment_rename]
  exact hπ n hn

end PhasePrices.Imaginary
