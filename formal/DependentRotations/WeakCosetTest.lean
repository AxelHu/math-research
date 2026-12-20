import DependentRotations.WeakBundle

/-!
# Testing inverse products

The test is an arbitrary function on the extension. Its restrictions
to the cosets of the compact kernel are continuous. There is no
measurability or continuity assumption between different cosets.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {I G K : Type*} [Group I] [Group G] [Group K]
  [MeasurableSpace G] {μ : Measure G} {d : G → G → ℝ}

omit [Group G] in
theorem preserving_mean {σ : G → G} (hσ : MeasurePreserving σ μ μ)
    {f : G → ℝ} (hf : Integrable f μ) : ∫ g, f (σ g) ∂μ = ∫ g, f g ∂μ := by
  have hm : AEStronglyMeasurable f (Measure.map σ μ) := by
    rw [hσ.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hσ.aemeasurable hm, hσ.map_eq]

namespace CosetData
variable (c : CosetData K I μ d)

/-- Orbit of the inverse product read at the identity label. -/
def inverseTest (F : K → ℝ) (k : K) (g : G) : ℝ := F (c.incl g * k⁻¹)

theorem inverse_at_one (F : K → ℝ) (k : K) : c.inverseTest F k 1 = F k⁻¹ := by
  rw [inverseTest, map_one, one_mul]

variable [TopologicalSpace G]

structure Test (F : K → ℝ) (L : ℝ) : Prop where
  bound : ∀ k, ‖F k‖ ≤ 1
  continuous : ∀ k, Continuous (fun g => F (k * c.incl g))
  lip : ∀ k g h, ‖F (k * c.incl g) - F (k * c.incl h)‖ ≤ d g h * L

variable {c} {L : ℝ} {F : K → ℝ}

def Test.sections (h : c.Test F L) (i : I) : C(G,ℝ) := ⟨_, h.continuous (c.lift i)⟩

theorem Test.bound_section (h : c.Test F L) (i : I) (g : G) :
    ‖h.sections i g‖ ≤ 1 := h.bound _

theorem Test.lip_section (h : c.Test F L) (i : I) (g g' : G) :
    ‖h.sections i g - h.sections i g'‖ ≤ d g g' * L := h.lip _ _ _

theorem Test.inverse_eq (h : c.Test F L) (k : K) (g : G) :
    h.sections (c.label k⁻¹) (c.fiber k⁻¹ 1 g) = c.inverseTest F k g := by
  change F (c.lift (c.label k⁻¹) * c.incl (c.fiber k⁻¹ 1 g)) = F (c.incl g * k⁻¹)
  congr 1
  simpa only [one_mul, c.lift_one] using c.fiber_eq k⁻¹ 1 g

include c in
omit [TopologicalSpace G] in
theorem inverse_twist (F : K → ℝ) (k : K) (g : G) :
    c.inverseTest F k g = F (k⁻¹ * c.incl (c.twist k g)) := by
  rw [inverseTest, c.twist_eq]
  congr 1
  group

theorem Test.lip_inverse (h : c.Test F L) (hL : 0 ≤ L) (k : K) (g g' : G) :
    ‖c.inverseTest F k g - c.inverseTest F k g'‖ ≤ d g g' * L := by
  rw [c.inverse_twist, c.inverse_twist]
  exact (h.lip _ _ _).trans (mul_le_mul_of_nonneg_right (c.twist_dist k _ _) hL)

variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ]

theorem Test.mean_inverse (h : c.Test F L) (k : K) :
    ∫ g, c.inverseTest F k g ∂μ = ∫ g, F (k⁻¹ * c.incl g) ∂μ := by
  simp only [c.inverse_twist]
  exact preserving_mean (c.twist_mp k) (compact_integrable (h.continuous k⁻¹))

end CosetData
end DependentRotations.Mixing
