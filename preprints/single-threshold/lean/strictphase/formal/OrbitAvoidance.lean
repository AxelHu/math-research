import FiniteArrangement

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : I → V →ₗ[ℝ] V}

/-- A nonzero invariant set cannot be trapped in any finite union of proper
    subspaces, even if that particular union is not invariant. -/
theorem Strong.escape (h : Strong T) {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X)
    {v : V} (hv : v ∈ X) (hn : v ≠ 0) {F : Set (Submodule ℝ V)}
    (fin : F.Finite) (small : ∀ U ∈ F, U ≠ ⊤) : ¬ X ⊆ covered F := by
  intro cover
  obtain ⟨G,fg,sub,hg⟩ := decompose X ⊤
  let R := (fun u : Submodule ℝ V × Submodule ℝ V => u.1 ⊓ u.2) '' (G ×ˢ F)
  have fr : R.Finite := (fg.prod fin).image _
  have gap : X ⊆ covered R := by
    intro w hw
    obtain ⟨A,hA,ha⟩ := sub ⟨hw,Submodule.mem_top⟩
    obtain ⟨B,hB,hb⟩ := cover hw
    exact ⟨A ⊓ B,⟨(A,B),⟨hA,hB⟩,rfl⟩,ha,hb⟩
  have inside : covered R ⊆ hull X := by
    rintro w ⟨_,⟨⟨A,B⟩,⟨hA,_⟩,rfl⟩,hw⟩
    exact hg ⟨A,hA,hw.1⟩
  have proper : ∀ U ∈ R, U ≠ ⊤ := by
    rintro _ ⟨⟨A,B⟩,⟨_,hB⟩,rfl⟩ e
    apply small B hB
    apply top_unique
    change A ⊓ B = ⊤ at e
    rw [← e]
    exact inf_le_right
  have maps (i : I) : Set.MapsTo (T i) (covered R) (covered R) := by
    intro t ht
    exact maps_hull (inv i) (inside ht) _ fr gap
  exact hn (h R fr proper maps _ (gap hv))

theorem Strong.avoid_kernel (h : Strong T) {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X)
    {v : V} (hv : v ∈ X) (hn : v ≠ 0) {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ x ∈ X, f x ≠ 0 := by
  by_contra! hc
  apply h.escape inv hv hn (Set.finite_singleton f.ker)
  · rintro U hU
    rw [show U = f.ker from hU]
    exact fun he => hf (LinearMap.ker_eq_top.mp he)
  · exact fun x hx => ⟨f.ker,rfl,LinearMap.mem_ker.mpr (hc x hx)⟩

end Irreducible
end FlagRecovery.Barrier
