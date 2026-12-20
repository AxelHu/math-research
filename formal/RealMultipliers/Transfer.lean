import RealMultipliers.Charts

/-! Passing between a holomorphic semigroup and its linearizing coordinate. -/

noncomputable section
open Filter Set Topology Function

namespace RealMultipliers

def ConjugateHomothetic (Ω : Set ℂ) (T : Set (ℂ → ℂ)) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω ∧ InjOn h Ω ∧
    ∀ g ∈ T, ∃ c : ℝ, c ≠ 0 ∧ ∃ b : ℂ, ∀ z ∈ Ω, h (g z) = (c : ℂ) * h z + b

/-- A word has a holomorphic extension to the coordinate image. Its values outside
the image are immaterial, so closure under composition is literal. -/
def transported (Ω : Set ℂ) (T : Set (ℂ → ℂ)) (h : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {G | ∃ g ∈ T, ∀ z ∈ Ω, G (h z) = h (g z)}

variable {Ω U : Set ℂ} {T : Set (ℂ → ℂ)} {h k : ℂ → ℂ} {a : ℝ}

namespace Chart
variable (C : Chart Ω U h k)
include C

theorem representative {g : ℂ → ℂ} (hg : g ∈ T) :
    h ∘ g ∘ k ∈ transported Ω T h := by
  refine ⟨g, hg, fun z hz => ?_⟩
  rw [comp_apply, comp_apply, C.left hz]

theorem dichotomy (maps : ∀ g ∈ T, MapsTo g Ω Ω)
    (H : Normalized U (transported Ω T h) a) :
    ConjugateHomothetic Ω T ∨ InvariantCurve Ω T := by
  obtain hhom | ⟨d, hd, line⟩ := H.affine_or_line
  · left
    refine ⟨h, C.hol, C.left.injOn, fun g hg => ?_⟩
    obtain ⟨c, hc, b, hb⟩ := hhom _ (C.representative hg)
    refine ⟨c, hc, b, fun z hz => ?_⟩
    simpa only [comp_apply, C.left hz] using hb (h z) (C.forward hz)
  · right
    let S := transported Ω T h
    let Γ := Ω ∩ h ⁻¹' (point d '' selected U S d)
    refine ⟨Γ, ?_, inter_subset_left, C.relatively_closed hd S, C.regular hd S, ?_⟩
    · refine ⟨k 0, C.backward H.zero, coord d 0, H.orbit_param hd line H.zero_mem, ?_⟩
      rw [point_coord hd (line _ H.zero_mem), C.right H.zero]
    · intro g hg z hz
      have he := H.maps_selected hd line (C.representative hg) hz.2
      refine ⟨maps g hg hz.1, ?_⟩
      simpa only [comp_apply, C.left hz.1] using he

end Chart
end RealMultipliers
