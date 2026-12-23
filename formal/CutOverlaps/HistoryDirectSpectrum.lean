import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

/-! Scalar extension of #246, DirectSpectrum. -/

noncomputable section

open Set Module

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [Field 𝕜]

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- A separating set of eigenfunctionals with distinct eigenvalues is
automatically a finite coordinate system after removing zero entries.
In particular, one can prescribe every nonzero coordinate independently. -/
theorem coordinates_of_eigenfunctionals [FiniteDimensional 𝕜 V]
    (S : V →ₗ[𝕜] V) (c : ℕ → Dual 𝕜 V) (e : ℕ → 𝕜)
    (he : Function.Injective e) (hs : ∀ j v, c j (S v) = e j * c j v)
    (hc : ∀ v, (∀ j, c j v = 0) → v = 0) :
    ∃ A : Finset ℕ, (∀ j, j ∈ A ↔ c j ≠ 0) ∧
      ∀ b : ℕ → 𝕜, ∃ v, ∀ j, c j v = if j ∈ A then b j else 0 := by
  classical
  let J := {j : ℕ | c j ≠ 0}
  have hi : LinearIndependent 𝕜 (fun j : J => c j) := by
    apply Module.End.eigenvectors_linearIndependent' S.dualMap (fun j : J => e j)
      (he.comp Subtype.coe_injective)
    intro j
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, j.property⟩
    ext v
    exact hs j v
  letI := hi.finite
  letI := Fintype.ofFinite J
  let B := LinearMap.pi (fun j : J => c j)
  have hb : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply hc
    intro j
    by_cases h : c j ≠ 0
    · exact congrFun hv (⟨j, h⟩ : J)
    · simp [not_ne_iff.mp h]
  have hdim : finrank 𝕜 V = finrank 𝕜 (J → 𝕜) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hb)
    rw [Module.finrank_pi]
    simpa only [Subspace.dual_finrank_eq] using hi.fintype_card_le_finrank
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hb
  let A := (Set.finite_coe_iff.mp hi.finite).toFinset
  have hm (j : ℕ) : j ∈ A ↔ c j ≠ 0 := Set.Finite.mem_toFinset _
  refine ⟨A, hm, ?_⟩
  intro b
  obtain ⟨v, hv⟩ := hsurj (fun j => b j)
  refine ⟨v, ?_⟩
  intro j
  split_ifs with hj
  · exact congrFun hv (⟨j, (hm j).mp hj⟩ : J)
  · have h : c j = 0 := not_ne_iff.mp (mt (hm j).mpr hj)
    simp [h]

end CutOverlaps.History.Direct
