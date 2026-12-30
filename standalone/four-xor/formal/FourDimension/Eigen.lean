module

public import FourReverse.Tensor
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


variable {E ι : Type*} [AddCommGroup E] [Module ℂ E]

/-- Find a common eigenvector inside a finite-dimensional subspace.
Commutation and invariance are only required on that subspace. -/
theorem joint_eigenline [Finite ι]
    (T : ι → E →ₗ[ℂ] E) {S : Submodule ℂ E} [FiniteDimensional ℂ S]
    (hn : ∃ v ∈ S, v ≠ 0) (hs : ∀ i, ∀ v ∈ S, T i v ∈ S)
    (hc : ∀ i j, ∀ v ∈ S, T i (T j v) = T j (T i v)) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ i, ∃ a : ℂ, T i v = a • v := by
  classical
  have stage (L : Finset ι) :
      ∃ U : Submodule ℂ E, U ≤ S ∧ (∃ v ∈ U, v ≠ 0) ∧
        (∀ i, ∀ v ∈ U, T i v ∈ U) ∧
        ∀ i ∈ L, ∃ a : ℂ, ∀ v ∈ U, T i v = a • v := by
    induction L using Finset.induction_on with
    | empty => exact ⟨S, le_rfl, hn, hs, by simp⟩
    | @insert i L _ ih =>
      obtain ⟨U, hu, hu', htu, he⟩ := ih
      let := Submodule.finiteDimensional_of_le hu
      let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr (U.ne_bot_iff.mpr hu')
      let R : Module.End ℂ U := (T i).restrict (htu i)
      obtain ⟨a, ha⟩ := R.exists_eigenvalue
      obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
      have heq : T i v = a • (v : E) := congrArg Subtype.val hv.apply_eq_smul
      let V : Submodule ℂ E := U ⊓ Module.End.eigenspace (T i) a
      refine ⟨V, inf_le_left.trans hu, ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.mpr heq⟩, ?_⟩, ?_, ?_⟩
      · exact fun h => hv.2 (Subtype.ext h)
      · intro j x hx
        refine ⟨htu j x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
        rw [hc i j x (hu hx.1), Module.End.mem_eigenspace_iff.mp hx.2, map_smul]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact ⟨a, fun _ hx => Module.End.mem_eigenspace_iff.mp hx.2⟩
        obtain ⟨b, hb⟩ := he j h
        exact ⟨b, fun x hx => hb x hx.1⟩
  let := Fintype.ofFinite ι
  obtain ⟨U, hu, ⟨v, hv, hn'⟩, _, he⟩ := stage Finset.univ
  refine ⟨v, hu hv, hn', fun i => ?_⟩
  obtain ⟨a, ha⟩ := he i (Finset.mem_univ _)
  exact ⟨a, ha v hv⟩

end FourDimension
