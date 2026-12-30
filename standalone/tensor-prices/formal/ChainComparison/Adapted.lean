module
public import ChainComparison.Flags
public import ChainComparison.Coordinates

/-!
# The simultaneous basis in coordinate form
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Flags
open Submodule
variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
  {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]

open Triple

def Adapted {ι : Type*} [Fintype ι] (b : Module.Basis ι k E) (U : Submodule k E) :=
  ∀ x, b.equivFun.symm x ∈ U ↔ x ∈ coord k {i | b i ∈ U}

lemma adapted_of_spans {S : Set E} [Fintype S]
    {b : Module.Basis S k E} (hb : ∀ i, b i = (i : E))
    {U : Submodule k E} (hu : SpansAt ⊤ S U) : Adapted b U := by
  classical
  intro x
  constructor
  · intro h
    have hh := hu (show b.equivFun.symm x ∈ (⊤ : Submodule k E) ⊓ U from ⟨mem_top,h⟩)
    let T := coord k {i | b i ∈ U}
    have hle : span k (S ∩ (U : Set E)) ≤ T.comap b.equivFun.toLinearMap := by
      apply span_le.mpr
      intro y hy
      let j : S := ⟨y,hy.1⟩
      change b.equivFun y ∈ T
      rw [show y = b j from (hb j).symm]
      intro i hi
      have hji : j ≠ i := by
        rintro rfl
        exact hi (by change b j ∈ U; rw [hb]; exact hy.2)
      rw [b.equivFun_self,ite_eq_right hji]
    have h' : b.equivFun (b.equivFun.symm x) ∈ T := hle hh
    rwa [b.equivFun.apply_symm_apply] at h'
  · intro hx
    rw [b.equivFun_symm_apply]
    apply U.sum_mem
    intro i _
    by_cases hi : b i ∈ U
    · exact U.smul_mem _ hi
    · rw [hx i hi,zero_smul]
      exact U.zero_mem

theorem two [FiniteDimensional k E]
    {U : α → Submodule k E} (hU : Monotone U)
    {V : β → Submodule k E} (hV : Monotone V) :
    ∃ S : Set E, ∃ _ : Fintype S, ∃ b : Module.Basis S k E,
      (∀ i, Adapted b (U i)) ∧ ∀ j, Adapted b (V j) := by
  classical
  obtain ⟨S,_,h,hsp,h₁,h₂⟩ := inside hU hV ⊤
  have hi : LinearIndependent k (fun i : S => (i : E)) := h
  let := hi.finite
  let : Fintype S := Fintype.ofFinite S
  have hspan : ⊤ ≤ span k (Set.range fun i : S => (i : E)) :=
    hsp.trans (span_mono fun y hy => ⟨⟨y,hy⟩,rfl⟩)
  let b := Module.Basis.mk hi hspan
  have hb : ∀ i, b i = (i : E) := Module.Basis.mk_apply hi hspan
  exact ⟨S,inferInstance,b,fun i => adapted_of_spans hb (h₁ i),
    fun j => adapted_of_spans hb (h₂ j)⟩

end Flags

end
end PhasePrices.ChainComparison
