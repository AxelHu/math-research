module
public import CommutingLifts.CumulantsProducts

/-!
# The shifted LLT theorem with its graded characteristic and determinant extraction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Equiv Stock Blocks Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType ChainWeight.cellType
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ}

namespace Setting
variable {g} (D : g.Setting s)

def weighted (u : V → Fin n) : ℤ[X] :=
  ∑ π : Part s, Series.mu π • D.value π u

theorem raw_eq (n : ℕ) : D.rawLLT n = enumerate (D.weighted (n := n)) := by
  unfold rawLLT
  simp_rw [products]
  exact sum_word _ _

theorem collect_eq (u : V → Fin n) : collect D.weighted u = D.alternating u := by
  unfold collect weighted alternating
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  rw [← smul_sum]
  apply congrArg (Series.mu π • ·)
  trans ∑ x : (inventory u).Word, D.value π ((inventory u).read x)
  · exact sum_congr (univ_eq _ _) fun _ _ => rfl
  unfold value
  rw [← sum_filter]
  exact sum_subtype (p := fun x => g.Valid ((inventory u).read x)) _
    (fun x => mem_filter.trans (and_iff_right (mem_univ _)))
    (fun x => (X : ℤ[X])^(D.total π ((inventory u).read x)))

theorem schur_coefficient (a : Fin n → ℕ) :
    schurCoeff a (D.rawLLT n) = Alternant.extract a D.alternating := by
  rw [raw_eq,coefficient]
  exact congrArg (Alternant.extract a) (funext D.collect_eq)

theorem inventory_coefficient (u : V → Fin n) :
    (D.rawLLT n).coeff (expVec (freq u)) = D.alternating u := by
  rw [raw_eq,coeff_inventory,collect_eq]

/-- A single finite graded representation works for all n, all
inventories and all partitions. Statements are in the integer
polynomial ring and include an actual product of LLT polynomials. -/
theorem LLT_product (K : Type*) [Field K] [CharZero K] :
    ∃ N : ℕ, (∀ d, Module.Finite K (D.RSpace d K)) ∧
      (∀ d, N < d → Subsingleton (D.RSpace d K)) ∧
      (∀ (n : ℕ) (u : V → Fin n),
        (X-1)^s * D.frobPoly K N u = (D.rawLLT n).coeff (expVec (freq u))) ∧
      (∀ (n : ℕ) (a : Fin n → ℕ), Antitone a →
        ∃ p : ℕ[X], (X-1)^s * p.map (Nat.castRingHom ℤ) = schurCoeff a (D.rawLLT n) ∧
          ∀ d, (p.coeff d : ℤ) = Alternant.extract a (Alternant.rank (D.rep d K))) := by
  obtain ⟨N,hb⟩ := D.bounded K
  have hf : ∀ d, Module.Finite K (D.RSpace d K) := fun _ => inferInstance
  refine ⟨N,hf,hb,?_,?_⟩
  · intro n u
    rw [inventory_coefficient,D.polynomial_formula hb]
  · intro n a ha
    rw [schur_coefficient]
    exact D.graded_schur K ha

end Setting
end Grid

end Cumulants

end
end CommutingLifts
