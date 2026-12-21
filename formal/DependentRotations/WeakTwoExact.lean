import DependentRotations.WeakTwoCover

/-!
# Two exact commutators with fixed first entries on each small ball
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

variable [FiniteDimensional ℝ E] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

local notation "H" => closedDerived K
local notation "d" => rotationDist ρ

theorem derived_cover (hc : ∀ y, Continuous fun g : K => ρ g y) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η → Covers H d C s := by
  haveI : CompactSpace H := closedDerived_compact
  obtain ⟨A,B,h⟩ := (derived_plane ρ hc).represent
  rw [← closedDerived_plane_eq ρ hc] at h
  exact cover hc h (closedDerived_spanned ρ hc)

theorem exact_pair (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Set.InjOn ρ (H : Set K)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η →
      ∃ a b : H, d a.val 1 + d b.val 1 ≤ C*s ∧
      ∀ x : H, d x.val 1 ≤ s^2 → ∃ u v : H, d u.val 1 + d v.val 1 ≤ C*s ∧
        ⁅a,u⁆ * ⁅b,v⁆ = x := by
  obtain ⟨C,η,hc',he,h⟩ := derived_cover ρ hc
  refine ⟨C,η,hc',he,?_⟩
  intro s hs hb
  obtain ⟨a,b,ha,hr⟩ := h s hs hb
  refine ⟨a,b,ha,?_⟩
  intro x hx
  obtain ⟨u,v,hu,hx'⟩ := hr x hx
  refine ⟨u,v,hu,?_⟩
  rw [rotationDist,norm_eq_zero,sub_eq_zero] at hx'
  apply Subtype.ext
  exact hf (moves a b u v).property x.property
    (LinearIsometryEquiv.ext fun y => DFunLike.congr_fun hx' y)

end DependentRotations.Mixing.Two
