module
public import CommutingLifts.OrthogonalJetsDifference
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The exterior-algebra homotopy for divided-difference coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Koszul

open CliffordAlgebra

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Use the exterior algebra of the dual, with all degrees present. -/
abbrev K (R E : Type*) [CommRing R] [AddCommGroup E] [Module R E] :=
  ExteriorAlgebra R (Module.Dual R E)

def diff (q : E) : K R E →ₗ[R] K R E :=
  contractLeft (Q := 0) (Module.Dual.eval R E q)

theorem square (q : E) (w : K R E) :
    diff q (diff q w) = 0 :=
  contractLeft_contractLeft (Module.Dual.eval R E q) w

theorem homotopy (q : E) (ℓ : Module.Dual R E) (w : K R E) :
    diff q (ExteriorAlgebra.ι R ℓ * w) + ExteriorAlgebra.ι R ℓ * diff q w =
      ℓ q • w := by
  change contractLeft (Q := 0) (Module.Dual.eval R E q) (ι 0 ℓ * w) +
    ι 0 ℓ * contractLeft (Q := 0) (Module.Dual.eval R E q) w = _
  rw [contractLeft_ι_mul, sub_add_cancel]
  rfl

/-- Only the fact that the tested operator kills the balancing relation is
needed. This formulation works for a general module, including a tensor
product of two noncyclic modules. -/
theorem scalar_boundary {V : Type*} [AddCommGroup V] [Module R V]
    (B Φ : V →ₗ[R] V) (h : ∀ v, Φ (B v) = 0) (a : Module.Dual R V)
    (q : V) (w : K R (V ⧸ LinearMap.range B))
    (hw : diff ((LinearMap.range B).mkQ q) w = 0) :
    a (Φ q) • w ∈ LinearMap.range (diff ((LinearMap.range B).mkQ q) : K R _ →ₗ[R] _) := by
  have h0 : LinearMap.range B ≤ LinearMap.ker (a.comp Φ) := by
    rintro _ ⟨v, rfl⟩
    simp [h]
  let ℓ := (LinearMap.range B).liftQ (a.comp Φ) h0
  refine ⟨ExteriorAlgebra.ι R ℓ * w, ?_⟩
  have he := homotopy ((LinearMap.range B).mkQ q) ℓ w
  rw [hw, mul_zero, add_zero] at he
  exact he

variable {S : Type*} [CommRing S] [Algebra R S]

theorem divided_boundary (x y : S) (f : Polynomial S) (hx : f.eval x = 0)
    (hy : f.eval y = 0) (a : Module.Dual R S) (q : S)
    (w : K R (S ⧸ LinearMap.range (LinearMap.mulLeft R (x-y))))
    (hw : diff ((LinearMap.range (LinearMap.mulLeft R (x-y))).mkQ q) w = 0) :
    a (Difference.divided f x y * q) • w ∈
      LinearMap.range (diff ((LinearMap.range (LinearMap.mulLeft R (x-y))).mkQ q) :
        K R _ →ₗ[R] _) := by
  apply scalar_boundary (LinearMap.mulLeft R (x-y))
    (LinearMap.mulLeft R (Difference.divided f x y)) _ a q w hw
  intro v
  simp only [LinearMap.mulLeft_apply, ← mul_assoc, Difference.descends f hx hy, zero_mul]

end Koszul

end OrthogonalJets

end
end CommutingLifts
