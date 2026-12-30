module

public import FourClasses.PID
public import Mathlib.Algebra.Polynomial.Module.AEval

@[expose] public section

/-! # Vanishing over a prime field without a chosen rational canonical form -/

noncomputable section
namespace FourClasses

open FourGame Polynomial

variable {G : Type*} [AddCommGroup G] {D : Diagonal G} {A : Pairing G}

theorem cyclic_stable (D : Diagonal G) (x : G) :
    ∀ y ∈ cyclic D x, D.M y ∈ cyclic D x := by
  intro y hy
  have h : cyclic D x ≤ (cyclic D x).comap D.M.toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨n,rfl⟩
    change D.M (D.M^[n] x) ∈ cyclic D x
    exact AddSubgroup.subset_closure ⟨n+1, Function.iterate_succ_apply' _ _ _⟩
  exact h hy

section Prime
variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]

def linearM (D : Diagonal G) : G →ₗ[ZMod p] G :=
  AddMonoidHom.toZModLinearMap p D.M.toAddMonoidHom

abbrev asPolynomials (D : Diagonal G) := Module.AEval (ZMod p) G (linearM p D)

def toPoly (D : Diagonal G) : G ≃ₗ[ZMod p] asPolynomials p D :=
  Module.AEval.of _ _ (linearM p D)

theorem poly_X (D : Diagonal G) (x : G) :
    (X : Polynomial (ZMod p)) • toPoly p D x = toPoly p D (D.M x) :=
  Module.AEval.X_smul_of (linearM p D) x

theorem poly_X_inv (D : Diagonal G) (x : asPolynomials p D) :
    (toPoly p D).symm ((X : Polynomial (ZMod p)) • x) =
      D.M ((toPoly p D).symm x) :=
  Module.AEval.of_symm_X_smul (linearM p D) x

theorem poly_cyclic (D : Diagonal G) (x : asPolynomials p D) (r : Polynomial (ZMod p)) :
    (toPoly p D).symm (r • x) ∈ cyclic D ((toPoly p D).symm x) := by
  induction r using Polynomial.induction_on with
  | C a =>
    rw [Module.AEval.C_smul, map_smul, ← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
    exact (cyclic D _).nsmul_mem (AddSubgroup.subset_closure ⟨0,rfl⟩) _
  | add f g hf hg =>
    rw [add_smul,map_add]
    exact (cyclic D _).add_mem hf hg
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, mul_smul, poly_X_inv]
    exact cyclic_stable _ _ _ ih

include p in
theorem prime_cover [Finite G] (D : Diagonal G) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → G →+ G),
      (∀ i, Intertwines D D (f i)) ∧ (∀ i, ∃ x, ∀ y, f i y ∈ cyclic D x) ∧
      ∑ i, f i = AddMonoidHom.id G := by
  let e := toPoly p D
  let _ : Finite (asPolynomials p D) := Finite.of_injective _ e.symm.injective
  obtain ⟨ι,fi,g,hg,hs⟩ := pid_cover (Polynomial (ZMod p)) (asPolynomials p D)
  let f (i : ι) := e.symm.toAddEquiv.toAddMonoidHom.comp
    ((g i).toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom)
  have he (i x) : f i x = (toPoly p D).symm (g i (toPoly p D x)) := rfl
  refine ⟨ι,fi,f,fun i x => ?_,fun i => ?_,?_⟩
  · rw [he, he, ← poly_X, map_smul, poly_X_inv]
  · obtain ⟨v,hv⟩ := hg i
    refine ⟨e.symm v,fun y => ?_⟩
    obtain ⟨r,hr⟩ := hv (e y)
    rw [he,hr]
    exact poly_cyclic _ _ _ _
  · ext x
    rw [AddMonoidHom.finsetSum_apply]
    simp only [he,← map_sum,hs,LinearEquiv.symm_apply_apply,AddMonoidHom.id_apply]

end Prime

theorem Admissible.prime_exponent [Finite G] (ha : Admissible D A) {p : ℕ}
    (hp : p.Prime) (hz : ∀ x : G, p • x = 0) : Kernel D A := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := AddCommGroup.zmodModule hz
  obtain ⟨ι,fi,f,hf,hc,hs⟩ := prime_cover p D
  exact ha.cyclic_cover f hf hc hs

end FourClasses
end
