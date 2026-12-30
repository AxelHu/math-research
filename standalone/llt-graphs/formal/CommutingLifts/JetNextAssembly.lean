module
public import CommutingLifts.JetNextBidiagonal

/-!
# From pairwise decompositions to the linear lift with fixed lower term
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Lift
open Module Adapted

variable {K V E I ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype E]

/-- A common basis is needed only for the admissible space and the individual
kernel conditions. The basis need not be a joint eigenbasis. -/
structure LocalData (b : Basis ι K V) (A : I → E → V →ₗ[K] V)
    (U : Submodule K V) (G : E → V) where
  J : E → Submodule K V
  admissible : ι → Prop
  labels : E → ι → Prop
  basis_U : On b admissible U
  basis_J : ∀ c, On b (labels c) (J c)
  kernel : ∀ c v, v ∈ U → (v ∈ J c ↔ ∀ i, A i c v = 0)
  liftable : ∀ c, G c ∈ U
  pairs : ∀ c d, d ≠ c → G c ∈ J c ⊔ J d

/-- Conditions on one triangular change of coordinates at a set of parameters. -/
structure Test (A : I → E → V →ₗ[K] V) (U : Submodule K V) (F : I → E → V)
    (δ : E → K) (Q : V ≃ₗ[K] V) where
  D : I → V →ₗ[K] V
  χ : I → K
  top : V →ₗ[K] V
  within : ∀ x ∈ U, ∀ i, D i x = χ i • x
  drop : ∀ i j c, D i (F j c) =
      χ i • F j c - if i = j then δ c • F j c else 0
  conj : ∀ i x, (D i + shifts A i) (Q x) = Q (D i x)
  separating : ∀ x, (∀ i, D i x = χ i • x) → top (Q x) = x
  high : ∀ x ∈ U, top x = x
  low : top (whole F) = 0

variable {b : Basis ι K V} {A : I → E → V →ₗ[K] V}
  {G : E → V} {U : Submodule K V} {F : I → E → V}

/-- The representatives are chosen before the parameters are given. -/
theorem assemble (localData : LocalData b A U G)
    (peel : ∀ i c, A i c (G c) = F i c)
    (row : ∀ i, shifts A i (whole F) = 0) :
    ∃ H : E → V, (∀ c, H c ∈ U) ∧ (∀ c, G c - H c ∈ localData.J c) ∧
      (∀ i c d, A i d (H c) = if c = d then F i c else 0) ∧
      ∀ δ : E → K, ∀ Q : V ≃ₗ[K] V, Test A U F δ Q →
        Q (lift δ H) = lift δ H + whole F := by
  obtain ⟨H,hh,he⟩ := derivatives localData.basis_U localData.basis_J
    localData.kernel G localData.liftable localData.pairs
  have eq (i : I) (c d : E) : A i d (H c) = if c = d then F i c else 0 := by
    rw [he, peel]
  refine ⟨H,hh,?_,eq,?_⟩
  · intro c
    refine (localData.kernel c _ (U.sub_mem (localData.liftable c) (hh c))).mpr ?_
    intro i
    rw [map_sub, peel, eq, ite_eq_left rfl, sub_self]
  · intro δ Q t
    exact triangular eq (fun i c => t.within _ (hh c) i) t.drop row Q t.top
      t.conj t.separating (fun c => t.high _ (hh c)) t.low
end Lift

end JetNext

end
end CommutingLifts
