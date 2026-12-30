module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Returning the local decomposition to a subspace and choosing simultaneous representatives
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Adapted
open Module

variable {K V ι E : Type*} [CommRing K] [AddCommGroup V] [Module K V]
   (b : Basis ι K V) (p : ι → Prop)

def On (U : Submodule K V) : Prop :=
  ∀ v, v ∈ U ↔ ∀ i, ¬ p i → b.repr v i = 0

/-- Choose the representative with all coordinates in the kernel set to zero. -/
def reduced (v : V) := b.repr.symm ((b.repr v).filter fun i => ¬p i)

lemma coeff (v : V) (i : ι) :
    b.repr (reduced b p v) i = if p i then 0 else b.repr v i := by
  unfold reduced
  rw [LinearEquiv.apply_symm_apply, Finsupp.filter_apply]
  split <;> simp_all

variable {b p} {q : ι → Prop} {U J H : Submodule K V} {v : V}

lemma removed (hj : On b p J) (v : V) : v - reduced b p v ∈ J := by
  rw [hj]
  intro i hi
  rw [map_sub, sub_apply, coeff, ite_eq_right hi, sub_self]

lemma preserves (p : ι → Prop) (hu : On b q U) (hv : v ∈ U) : reduced b p v ∈ U := by
  rw [hu]
  intro i hi
  rw [coeff, (hu _).mp hv i hi, ite_self]

lemma other (hj : On b p J) (hh : On b q H) (hv : v ∈ J ⊔ H) :
    reduced b p v ∈ H := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [hh]
  intro i hi
  rw [coeff]
  split
  · rfl
  next hn =>
    rw [map_add, add_apply, (hj _).mp hx i hn, (hh _).mp hy i hi, add_zero]

theorem inside {u : ι → Prop} (hu : On b u U) (hj : On b p J) (hh : On b q H) :
    U ⊓ (J ⊔ H) = (U ⊓ J) ⊔ (U ⊓ H) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨huv,hv⟩ := Submodule.mem_inf.mp hv
    have keep := preserves p hu huv
    exact Submodule.mem_sup.mpr ⟨v - reduced b p v, ⟨U.sub_mem huv keep, removed hj v⟩,
      reduced b p v, ⟨keep, other hj hh hv⟩, sub_add_cancel _ _⟩
  · exact sup_le (inf_le_inf_left U le_sup_left) (inf_le_inf_left U le_sup_right)

variable {u : ι → Prop} {r : E → ι → Prop} {L : E → Submodule K V}

theorem simultaneous (hu : On b u U) (hl : ∀ c, On b (r c) (L c))
    (g : E → V) (hg : ∀ c, g c ∈ U) (pairs : ∀ c d, d ≠ c → g c ∈ L c ⊔ L d) :
    ∃ h : E → V, (∀ c, h c ∈ U) ∧ (∀ c, g c - h c ∈ L c) ∧
        ∀ c d, d ≠ c → h c ∈ L d := by
  exact ⟨fun c => reduced b (r c) (g c), fun c => preserves _ hu (hg c),
    fun c => removed (hl c) _, fun c d e => other (hl c) (hl d) (pairs c d e)⟩

variable {I : Type*} {D : I → E → V →ₗ[K] V}

/-- Tailored to several equations per edge. The common-kernel description
is required only on the admissible submodule. -/
theorem derivatives (hu : On b u U) (hl : ∀ c, On b (r c) (L c))
    (identify : ∀ c v, v ∈ U → (v ∈ L c ↔ ∀ i, D i c v = 0))
    (g : E → V) (hg : ∀ c, g c ∈ U) (pairs : ∀ c d, d ≠ c → g c ∈ L c ⊔ L d) :
    ∃ h : E → V, (∀ c, h c ∈ U) ∧
      ∀ i c d, D i d (h c) = if c = d then D i c (g c) else 0 := by
  obtain ⟨h,hh,he,ho⟩ := simultaneous hu hl g hg pairs
  refine ⟨h, hh, ?_⟩
  intro i c d
  split
  next e =>
    subst d
    have val := (identify c _ (U.sub_mem (hg c) (hh c))).mp (he c) i
    rw [map_sub, sub_eq_zero] at val
    exact val.symm
  next ne => exact (identify d _ (hh c)).mp (ho c d (Ne.symm ne)) i
end Adapted

end JetNext

end
end CommutingLifts
