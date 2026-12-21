import PairedEntropy.Reciprocal

/-! Greedy orthogonalization of a pair of finite sets in arbitrary dimension. The output counts labels. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {U : Submodule ℝ E} {S : Finset I} {T : Finset K} {x : I → E} {y : K → E}
  {M P B : ℝ}

/-- Product of the dimension-dependent constants in the scalar steps. -/
def gramCost : ℕ → ℝ → ℝ → ℝ
  | 0,_,_ => 1
  | n+1,M,P => factor M P * gramCost n M (P+P)

theorem factor_one (hm : 0 ≤ M) (hp : 0 ≤ P) : 1 ≤ factor M P := by
  unfold factor
  linarith only [hm,hp]

theorem gram_one (n : ℕ) (hm : 0 ≤ M) (hp : 0 ≤ P) : 1 ≤ gramCost n M P := by
  induction n generalizing P with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gramCost]
    exact one_le_mul_of_one_le_of_one_le (factor_one hm hp) (ih (add_nonneg hp hp))

theorem tight_zero {n : ℕ} [FiniteDimensional ℝ E]
    (hz : finrank ℝ U = 0) (hx : ∀ i ∈ S, x i ∈ U) : tight S x B n := by
  have he := Submodule.finrank_eq_zero.mp hz
  have h : ∀ i ∈ S, x i = 0 := fun i hi => (Submodule.mem_bot ℝ).mp (he ▸ hx i hi)
  intro i hi j hj
  simp [h i hi,h j hj]

/-- Two small-diameter subfamilies capture a proportion at least
1 / (gramCost n M P * B^n) of all pairs. No separation is required. -/
theorem gram [FiniteDimensional ℝ E] (n : ℕ) (hu : finrank ℝ U = n)
    (hs : S.Nonempty) (ht : T.Nonempty) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hb : 1 ≤ B) (D : Pairing U S T x y M P B) :
    ∃ A : Finset I, ∃ C : Finset K, A ⊆ S ∧ C ⊆ T ∧ A.Nonempty ∧ C.Nonempty ∧
      tight A x B n ∧ tight C y B n ∧
      (S.card:ℝ)*T.card ≤ gramCost n M P * B^n * ((A.card:ℝ)*C.card) := by
  induction n generalizing U S T x y P with
  | zero =>
    refine ⟨S,T,Subset.rfl,Subset.rfl,hs,ht,tight_zero hu (fun i hi => (D.left i hi).1),
      tight_zero hu (fun j hj => (D.right j hj).1),?_⟩
    simp [gramCost]
  | succ n ih =>
    obtain ⟨e,σ,τ,W⟩ := pivot hu hs ht hp D
    obtain ⟨S',T',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := select_axes hs ht hb D W
    obtain ⟨A,C,hA,hC,hA',hC',hX,hY,hZ⟩ :=
      ih (cut_dim hu W.mem W.unit) h₃ h₄ (add_nonneg hp hp) h₈
    refine ⟨A,C,hA.trans h₁,hC.trans h₂,hA',hC',?_,?_,?_⟩
    · rw [Nat.cast_succ]
      exact tight_lift W.unit (zero_le_one.trans hb) hA h₆ hX
    · rw [Nat.cast_succ]
      exact tight_lift W.unit (zero_le_one.trans hb) hC h₇ hY
    · have hf := zero_le_one.trans (factor_one hm hp)
      have hb' := zero_le_one.trans hb
      refine h₅.trans ((mul_le_mul_of_nonneg_left hZ (mul_nonneg hf hb')).trans_eq ?_)
      rw [gramCost,pow_succ]
      ring

end PairedEntropy
