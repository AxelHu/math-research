import ChainSpectra.Accumulation
import Mathlib.Order.Preorder.Chain

/-! No measurability or topological structure on the order is needed. -/

open Set
namespace ChainSpectra

variable {I : Type*}

def compatible (r : I → I → Prop) := {s : Set I | IsChain r s}

theorem hereditary_compatible (r : I → I → Prop) : Hereditary (compatible r) :=
  fun _ _ hs hsub => IsChain.mono hsub hs

theorem closed_compatible (r : I → I → Prop) : IsClosed (compatible r) := by
  apply (isClosed_iff_derivedSet_subset _).mpr
  intro s hs i hi j hj hne
  obtain ⟨t,ht,_,ha⟩ := derived_cube.mp hs _ ((finite_singleton i).insert j)
  have hi' : i ∈ t := (ha i (.inr rfl)).mp hi
  have hj' : j ∈ t := (ha j (.inl rfl)).mp hj
  exact ht hi' hj' hne

end ChainSpectra
