import ExposureLength.FloorAnchor

/-! The one-row saving occurs exactly when domination fails.
The unbounded normal supplies a reserve outside the original cone. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

def deficit (K : Set E) (R : E → ℝ) :=
  if ∃ h ∈ DualFace K R, UnboundedRatio K R h then 1 else 0

theorem deficit_le (K : Set E) (R : E → ℝ) : deficit K R ≤ 1 := by
  unfold deficit
  split <;> decide

theorem deficit_iff : deficit K R = 1 ↔ ∃ h ∈ DualFace K R, UnboundedRatio K R h := by
  unfold deficit
  split <;> simp_all

theorem ratio_outside (hu : UnboundedRatio K R h) : h ∉ bounded K R := by
  rintro ⟨c,hc,hb⟩
  obtain ⟨x,hx,hpos⟩ := hu c hc
  exact hpos.not_ge ((le_abs_self _).trans (hb _ hx))

theorem no_deficit_iff :
    deficit K R = 0 ↔ Submodule.span ℝ (DualFace K R) ≤ bounded K R := by
  constructor
  · intro he
    apply Submodule.span_le.mpr
    intro g hg
    by_contra hn
    have hp := deficit_iff.mpr ⟨g,hg,not_bound_ratio hg hn⟩
    omega
  intro hs
  have hn : deficit K R ≠ 1 := by
    intro hp
    obtain ⟨g,hg,hu⟩ := deficit_iff.mp hp
    exact ratio_outside hu (hs (Submodule.subset_span hg))
  have h := deficit_le K R
  omega

variable [FiniteDimensional ℝ E]

theorem deficit_dimension (K : Set E) (R : E → ℝ) :
    deficit K R = 1 ↔
      finrank ℝ (Submodule.span ℝ (DualFace K R) ⊓ bounded K R :
        Submodule ℝ (E →ₗ[ℝ] ℝ)) < finrank ℝ (Submodule.span ℝ (DualFace K R)) := by
  constructor
  · intro he
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    have hz := no_deficit_iff.mpr (h.trans inf_le_right)
    omega
  intro h
  by_contra hn
  have hb := deficit_le K R
  have h0 : deficit K R = 0 := by omega
  exact h.not_ge (Submodule.finrank_mono (le_inf le_rfl (no_deficit_iff.mp h0)))

variable {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ} {s : Finset ι}

theorem reserve (hm : MaximumOn K F R) (hr : ∀ y ∈ K, 0 ≤ R y)
    (hs : ∀ i ∈ s, boundedBy K R (-F i)) :
    ∃ h ∈ DualFace K R, deficit K R = 1 →
      ∃ y ∈ jointKernel F s, 0 < h y ∧ ∀ i, F i y ≤ 0 := by
  by_cases h1 : deficit K R = 1
  · obtain ⟨h,hh,hu⟩ := deficit_iff.mp h1
    exact ⟨h,hh,fun _ => reserve_joint hm hr hu hs⟩
  exact ⟨0,fun _ _ => ⟨le_rfl,fun _ => rfl⟩,fun he => (h1 he).elim⟩

end TangentChains.Minorants
