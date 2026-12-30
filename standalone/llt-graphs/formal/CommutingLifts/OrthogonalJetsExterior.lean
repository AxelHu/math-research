module
public import CommutingLifts.OrthogonalJetsKrylov
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Cyclicity for the exterior powers of a cyclic endomorphism
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Krylov

open Module exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {r k : ℕ}

/-- The wedge indexed by a list of powers, allowing repetitions. -/
def wedge (v : ℕ → M) (m : Fin k → ℕ) : ⋀[R]^k M :=
  ιMulti R k (v ∘ m)

/-- With a cyclic basis the elementary shifts generate the full exterior power.
No bound on the characteristic is needed for this statement. -/
theorem exterior_cyclic (b : Basis (Fin r) R M) (v : ℕ → M)
    (hb : ∀ i : Fin r, b i = v i.val) (P : Submodule R (⋀[R]^k M))
    (h₀ : wedge v Fin.val ∈ P)
    (helem : ∀ m, wedge v m ∈ P → ∀ l,
      ∑ T ∈ powersetCard l univ, wedge v (step m T) ∈ P) :
    P = ⊤ := by
  have halt : ∀ m : Fin k → ℕ, ¬ Function.Injective m → wedge (R := R) v m = 0 := by
    intro m hn
    apply AlternatingMap.map_eq_zero_of_not_injective
    exact fun h => hn h.of_comp
  apply top_unique
  rw [← (b.exteriorPower k).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  rw [basis_apply, ιMulti_family]
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  have hm : StrictMono (fun i => (e i).val) := fun _ _ h => e.strictMono h
  have hh : (b ∘ e) = v ∘ (fun i => (e i).val) := funext fun i => hb (e i)
  rw [hh]
  exact generate P (wedge v) h₀ halt helem _ hm

end Krylov

end OrthogonalJets

end
end CommutingLifts
