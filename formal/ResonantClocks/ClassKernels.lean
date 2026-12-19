import ResonantClocks.LabelEntropy
import Mathlib.LinearAlgebra.Pi

/-! The invariant subspaces of the block operators are exactly the direct
sums of class kernels. No topological assumption on the groups is needed. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {J : Type*} [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j))

def operators : Set ((∀ j, Y j) →ₗ[ℝ] (∀ j, Y j)) :=
  {T | ∃ (j : J) (g : Y j ≃ₗ[ℝ] Y j), g ∈ H j ∧
    T = (LinearMap.single ℝ Y j).comp (g.toLinearMap.comp (LinearMap.proj j))}

def factor (V : Submodule ℝ (∀ j, Y j)) (j : J) : Submodule ℝ (Y j) :=
  V.comap (LinearMap.single ℝ Y j)

def invariant (U : ∀ j, Submodule ℝ (Y j)) : Prop :=
  ∀ j (g : Y j ≃ₗ[ℝ] Y j), g ∈ H j → (U j).map g.toLinearMap = U j

theorem single_mem {V : Submodule ℝ (∀ j, Y j)} (hV : Stable (operators H) V)
    {x : ∀ j, Y j} (hx : x ∈ V) (j : J) (g : Y j ≃ₗ[ℝ] Y j) (hg : g ∈ H j) :
    Pi.single j (g (x j)) ∈ V :=
  hV _ ⟨j,g,hg,rfl⟩ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem factor_invariant {V : Submodule ℝ (∀ j, Y j)} (hV : Stable (operators H) V) :
    invariant H (factor V) := by
  have hf (j : J) (g : Y j ≃ₗ[ℝ] Y j) (hg : g ∈ H j)
      (x : Y j) (hx : x ∈ factor V j) : g x ∈ factor V j := by
    change Pi.single j x ∈ V at hx
    change Pi.single j (g x) ∈ V
    simpa only [Pi.single_eq_same] using single_mem H hV hx j g hg
  intro j g hg
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hf j g hg x hx
  · intro y hy
    exact ⟨g.symm y,hf j g.symm ((H j).inv_mem hg) y hy,g.apply_symm_apply y⟩

theorem factor_pi (U : ∀ j, Submodule ℝ (Y j)) :
    factor (Submodule.pi Set.univ U) = U := by
  funext j
  ext x
  change Pi.single j x ∈ Submodule.pi Set.univ U ↔ _
  rw [Submodule.mem_pi]
  constructor
  · intro h
    simpa using h j (Set.mem_univ j)
  · intro hx i _
    by_cases hi : i = j
    · subst i
      simpa using hx
    · rw [Pi.single_eq_of_ne hi]
      exact (U i).zero_mem

theorem pi_stable {U : ∀ j, Submodule ℝ (Y j)} (hU : invariant H U) :
    Stable (operators H) (Submodule.pi Set.univ U) := by
  rintro _ ⟨j,g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
  have hm : g (x j) ∈ U j := by
    rw [← hU j g hg]
    exact ⟨x j,Submodule.mem_pi.mp hx j (Set.mem_univ _),rfl⟩
  rw [← factor_pi U] at hm
  exact hm

theorem stable_iff [Fintype J] (V : Submodule ℝ (∀ j, Y j)) :
    Stable (operators H) V ↔
      ∃ U : ∀ j, Submodule ℝ (Y j), invariant H U ∧ V = Submodule.pi Set.univ U := by
  constructor
  · intro hV
    refine ⟨factor V,factor_invariant H hV,?_⟩
    apply le_antisymm
    · intro x hx
      exact Submodule.mem_pi.mpr fun j _ => single_mem H hV hx j 1 (H j).one_mem
    · intro x hx
      rw [← Finset.univ_sum_single x]
      exact V.sum_mem fun j _ => Submodule.mem_pi.mp hx j (Set.mem_univ _)
  · rintro ⟨U,hU,rfl⟩
    exact pi_stable H hU

end ResonantClocks.LabelTests
