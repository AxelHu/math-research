module

public import PhaseDetection.GlueRows
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-!
# Wiring on a connected linear configuration

A circuit is a minimally dependent set of column indices. We use the
common-circuit characterization of matroid connectivity, allowing
parallel but distinct labels.
-/

open Submodule Set
namespace PhaseDetection
open Glue

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {C S : Set J} {j k : J}

/-- Every deletion in a circuit restores linear independence. -/
def Circuit (L : J → V →ₗ[F] F) (C : Set J) : Prop :=
  ¬LinearIndepOn F L C ∧ ∀ j ∈ C, LinearIndepOn F L (C \ {j})

def Connected (L : J → V →ₗ[F] F) : Prop :=
  ∀ j k, j ≠ k → ∃ C, Circuit L C ∧ j ∈ C ∧ k ∈ C

theorem Circuit.forces (h : Circuit L C) (hj : j ∈ C) :
    Forces L j (C \ {j}) := by
  have hm : L j ∈ span F (L '' (C \ {j})) := by
    by_contra hn
    have hi := (h.2 j hj).insert hn
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hj] at hi
    exact h.1 hi
  intro x hx
  let ev : (V →ₗ[F] F) →ₗ[F] F := LinearMap.applyₗ x
  have le : span F (L '' (C \ {j})) ≤ ev.ker := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hx i hi
  exact le hm

theorem Circuit.essential [Finite J] (h : Circuit L C) (hj : j ∈ C)
    (hk : k ∈ C) (hne : j ≠ k) : Essential L j (C \ {j}) k := by
  have hind := h.2 k hk
  have no := hind.notMem_span (show j ∈ C \ {k} from ⟨hj, hne⟩)
  let T := (C \ {k}) \ {j}
  rw [Set.image_eq_range] at no
  by_contra he
  apply no
  apply mem_span_of_iInf_ker_le_ker
  intro x hx
  change L j x = 0
  by_contra hxne
  apply he
  refine ⟨x, hxne, fun i hi hik => ?_⟩
  exact ((Submodule.mem_iInf _).mp hx) (⟨i, ⟨hi.1, hik⟩, hi.2⟩ : T)

/-- It suffices that each column lie in a common circuit with a column
that can be nonzero while the first one vanishes. -/
theorem Connected.wiring_of_separation [Finite J] (h : Connected L)
    (hsep : ∀ j, ∃ k x, L j x = 0 ∧ L k x ≠ 0) : Wiring L := by
  constructor
  · intro j
    obtain ⟨k, x, hx, hkx⟩ := hsep j
    have hjk : j ≠ k := by
      rintro rfl
      exact hkx hx
    obtain ⟨C, hc, hj, hk⟩ := h j k hjk
    have more : ∃ l ∈ C, j ≠ l ∧ k ≠ l := by
      by_contra hn
      apply hkx
      apply hc.forces hk x
      intro i hi
      have he : j = i := by
        by_contra hji
        exact hn ⟨i, hi.1, hji, Ne.symm hi.2⟩
      rw [← he, hx]
    obtain ⟨l, hl, hjl, hkl⟩ := more
    exact ⟨C \ {j}, hc.forces hj, k, l, hkl, hc.essential hj hk hjk,
      hc.essential hj hl hjl⟩
  · intro j k hjk
    obtain ⟨C, hc, hj, hk⟩ := h j k hjk
    exact ⟨C \ {j}, hc.forces hj, hc.essential hj hk hjk⟩

/-- A jointly injective system in dimension at least two has all the
extra separation needed for column addition. -/
theorem Connected.wiring [Finite J] [FiniteDimensional F V] (h : Connected L)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hdim : 2 ≤ Module.finrank F V) : Wiring L := by
  apply h.wiring_of_separation
  intro j
  by_contra hno
  have hi : Function.Injective (L j) := by
    intro x y he
    apply hinj
    intro k
    by_contra hne
    apply hno
    exact ⟨k, x - y, by rw [map_sub, he, sub_self],
      by simpa only [map_sub] using sub_ne_zero.mpr hne⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hle
  omega

end PhaseDetection
