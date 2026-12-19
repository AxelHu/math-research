import ProductFibres.Tests
import PadicOverlap.Cell
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Exact observation kernels. For a product take as operators the
coordinate projections and the extended rotations of each class. The
invariant closure takes care of all orbits at once. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (H : Set (Y →ₗ[ℝ] Y))

def Stable (V : Submodule ℝ Y) : Prop := ∀ T ∈ H, V.map T ≤ V

def closure (A : Set Y) : Submodule ℝ Y :=
  sInf {V | Stable H V ∧ A ⊆ (V : Set Y)}

theorem stable_closure (A : Set Y) : Stable H (closure H A) := by
  intro T hT y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  apply Submodule.mem_sInf.mpr
  intro V hV
  exact hV.1 T hT (Submodule.mem_map.mpr ⟨x,Submodule.mem_sInf.mp hx V hV,rfl⟩)

theorem closure_le {V : Submodule ℝ Y} (hV : Stable H V) (A : Set Y) :
    closure H A ≤ V ↔ A ⊆ (V : Set Y) := by
  constructor
  · intro h x hx
    exact h (Submodule.mem_sInf.mpr fun _ hU => hU.2 hx)
  · exact fun h => sInf_le (show V ∈ {U | Stable H U ∧ A ⊆ (U : Set Y)} from ⟨hV,h⟩)

theorem stable_iSup {J : Sort*} {R : J → Submodule ℝ Y} (h : ∀ j, Stable H (R j)) :
    Stable H (⨆ j, R j) := by
  intro T hT
  rw [Submodule.map_iSup]
  exact iSup_mono fun j => h j T hT

theorem quotient_test {X : Type*} {V : Submodule ℝ Y} (hV : Stable H V)
    (f g : X → Y) :
    V.mkQ ∘ f = V.mkQ ∘ g ↔ closure H (Set.range (fun x => f x - g x)) ≤ V := by
  rw [closure_le H hV]
  constructor
  · rintro he _ ⟨x,rfl⟩
    have hm : f x - g x ∈ V.mkQ.ker := LinearMap.sub_mem_ker_iff.mpr (congrFun he x)
    rwa [V.ker_mkQ] at hm
  · intro h
    funext x
    apply LinearMap.sub_mem_ker_iff.mp
    rw [V.ker_mkQ]
    exact h (Set.mem_range_self x)

variable [FiniteDimensional ℝ Y] {J : Type*} [Countable J] {W X : J → Type*}
    [∀ j, Fintype (W j)] (A : ∀ j, W j → X j → Y)

/-- One countable list works simultaneously for every finite label law.
The same list works after recording arbitrary terminal data. -/
theorem representatives :
    ∃ S : Set (Submodule ℝ Y), S.Countable ∧ (∀ V ∈ S, Stable H V) ∧
      ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧ ∀ (j : J) (w v : W j),
        (U.mkQ ∘ A j w = U.mkQ ∘ A j v ↔ V.mkQ ∘ A j w = V.mkQ ∘ A j v) := by
  let I := Σ j : J, W j × W j
  let R : I → Submodule ℝ Y := fun i =>
    closure H (Set.range (fun x => A i.1 i.2.1 x - A i.1 i.2.2 x))
  obtain ⟨S,hs,hgen,hr⟩ := ProductFibres.countable_tests R
  have hstable : ∀ V ∈ S, Stable H V := by
    intro V hV
    obtain ⟨s,rfl⟩ := hgen V hV
    exact stable_iSup H (fun i => stable_iSup H fun _ => stable_closure H _)
  refine ⟨S,hs,hstable,?_⟩
  intro V hV
  obtain ⟨U,hU,hUV,he⟩ := hr V
  refine ⟨U,hU,hUV,?_⟩
  intro j w v
  rw [quotient_test H (hstable _ hU),quotient_test H hV]
  exact he ⟨j,w,v⟩

end ResonantClocks.LabelTests
