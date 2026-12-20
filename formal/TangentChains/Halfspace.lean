import TangentChains.Eliminate

/-! Eliminate any finite-dimensional space of translations.
If a finite union of positive halfspaces covers {h>0}, it
covers with a uniform multiplicative margin. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

def PositiveCover (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (h : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ p ∈ K, 0 < h p → ∃ i, 0 < F i p

def Margin (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (h : E →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, 0 < h p → ∃ i, h p ≤ C * F i p

namespace Elimination

theorem span_steps (V : Finset E) (A : Finset (E →ₗ[ℝ] ℝ)) :
    ∃ B : Finset (E →ₗ[ℝ] ℝ), ∀ (x : E) (b : ℝ),
      (∃ y ∈ Submodule.span ℝ (V : Set E), ∀ f ∈ A, f (x+y) ≤ b) ↔ ∀ g ∈ B, g x ≤ b := by
  induction V using Finset.induction_on generalizing A with
  | empty => exact ⟨A,fun _ _ => by simp⟩
  | @insert v V _ ih =>
    obtain ⟨B,hB⟩ := ih (reduced A v)
    refine ⟨B,fun x b => ?_⟩
    rw [Finset.coe_insert,← hB]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,z,hz,rfl⟩ := Submodule.mem_span_insert.mp hy
      refine ⟨z,hz,(one_step A v _ _).mp ⟨a,?_⟩⟩
      rwa [add_assoc,add_comm z]
    rintro ⟨z,hz,h⟩
    obtain ⟨a,ha⟩ := (one_step A v _ _).mpr h
    refine ⟨a • v + z,Submodule.mem_span_insert.mpr ⟨a,z,hz,rfl⟩,?_⟩
    rwa [add_comm (a • v) z,← add_assoc]

variable [FiniteDimensional ℝ E]

theorem subspace (V : Submodule ℝ E) (A : Finset (E →ₗ[ℝ] ℝ)) :
    ∃ B : Finset (E →ₗ[ℝ] ℝ), ∀ (x : E) (b : ℝ),
      (∃ y ∈ V, ∀ f ∈ A, f (x+y) ≤ b) ↔ ∀ g ∈ B, g x ≤ b := by
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian V
  rw [← hS]
  exact span_steps S A

end Elimination

theorem margin_of_halfspace [FiniteDimensional ℝ E] [Finite ι]
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ}
    (hc : ∀ x, 0 < h x → ∃ i, 0 < F i x) (K : Set E) : Margin K F h := by
  by_cases hx : ∃ x, 0 < h x
  case neg => exact ⟨1,one_pos,fun x _ hp => (hx ⟨x,hp⟩).elim⟩
  letI := Fintype.ofFinite ι
  obtain ⟨x,hx⟩ := hx
  let z := (h x)⁻¹ • x
  have hz : h z = 1 := by unfold z; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx.ne']
  let A := Finset.univ.image F
  obtain ⟨B,hB⟩ := Elimination.subspace h.ker A
  have hh : ∃ g ∈ B, 0 < g z := by
    by_contra! hn
    obtain ⟨y,hy,he⟩ := (hB z 0).mpr hn
    have hp : 0 < h (z+y) := by rw [map_add,hz,LinearMap.mem_ker.mp hy,add_zero]; exact one_pos
    obtain ⟨i,hi⟩ := hc _ hp
    exact hi.not_ge (he (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i)))
  obtain ⟨g,hg,hg'⟩ := hh
  refine ⟨(g z)⁻¹,inv_pos.mpr hg',?_⟩
  intro p _ hp
  obtain ⟨i,_⟩ := hc p hp
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => F j p)
    (show (Finset.univ : Finset ι).Nonempty from ⟨i,Finset.mem_univ _⟩)
  refine ⟨j,?_⟩
  have hy : p - h p • z ∈ h.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,hz,smul_eq_mul,mul_one,sub_self]
  have hb : ∀ f ∈ A, f (h p • z + (p - h p • z)) ≤ F j p := by
    rw [add_sub_cancel]
    intro f hf
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hf
    exact hm l hl
  have hl := (hB _ _).mp ⟨_,hy,hb⟩ g hg
  rw [map_smul,smul_eq_mul] at hl
  rwa [le_inv_mul_iff₀ hg',mul_comm (g z)]

end TangentChains
