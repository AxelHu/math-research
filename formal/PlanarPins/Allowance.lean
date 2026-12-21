import PlanarPins.Tolerance
import PlanarPins.Rigidity

/-! A uniform endpoint tolerance, derived from the two finite information tests. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t e η : ℝ} {f g X : ℝ → ℝ}

theorem finite_tolerance (ht : 1/2 < t) (ht' : t ≤ 2)
    (he : 0 ≤ e) (hη : η ≤ 1) (hl : 20*e ≤ η*bend t)
    (F : Profile 2 (t-e) f) (G : Profile 2 (source t-e) g) (Y : Profile 2 0 X)
    (A : Segments f X) (B : Sampled g X) : CloseShape t (2*η/3) f g X := by
  have hp : 0 < bend t := by unfold bend stop; linarith only [ht]
  have h₁ : bend t ≤ 1 := by unfold bend stop; linarith only [ht']
  have h₂ : 2*e ≤ bend t := by
    linarith only [he,hl,mul_le_mul_of_nonneg_right hη hp.le]
  have h₃ : 1/2 < t-e := by unfold bend stop at h₂; linarith only [ht,h₂]
  have h₄ : 0 ≤ η := nonneg_of_mul_nonneg_left (by linarith only [he,hl] : 0 ≤ η*bend t) hp
  have h₅ : 2*e ≤ bend t*(η/10) := by linarith only [hl]
  have S : Steps (t-e) f X := ⟨h₃,by linarith only [ht',he],F,Y,A.local_bound⟩
  have hs : source t-e ≤ g 1 := by simpa using G.floor 1 ⟨zero_le_one,le_rfl⟩
  exact (close_shape S G.zero hs B.distance he h₂ h₅).relax
    (by linarith only [hl,h₄,mul_le_mul_of_nonneg_left h₁ h₄])

theorem tolerance_choice (ht : 1/2 < t) (ht' : t ≤ 2) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e < 1/8 ∧ e = min η 1*bend t/20 ∧ 20*e ≤ min η 1*bend t := by
  have hm : 0 < min η 1 := lt_min hη zero_lt_one
  have hp : 0 < bend t := by unfold bend stop; linarith only [ht]
  have hc : bend t ≤ 1 := by unfold bend stop; linarith only [ht']
  have h := mul_pos hm hp
  have h' := mul_le_mul_of_nonneg_right (min_le_right η 1) hp.le
  exact ⟨_,by linarith only [h],by linarith only [h',hc],rfl,by linarith only [h]⟩

theorem CloseShape.finite_depths (S : CloseShape t (2*η/3) f g X)
    (f' g' : ℝ → ℝ)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, |f' u-f u| ≤ η/3)
    (hg : ∀ u ∈ Icc (0:ℝ) 1, |g' u-g u| ≤ η/3) :
    |f' 1-t| ≤ η ∧ |g' 1-source t| ≤ η ∧
      ∀ u ∈ Icc (0:ℝ) 1, pinFloor t u-η ≤ f' u ∧ sourceFloor t u-η ≤ g' u := by
  have h₁ := abs_le.mp (hf 1 ⟨zero_le_one,le_rfl⟩)
  have h₂ := abs_le.mp (hg 1 ⟨zero_le_one,le_rfl⟩)
  have h₃ := abs_le.mp S.finalPin
  have h₄ := abs_le.mp S.finalSource
  refine ⟨abs_le.mpr ⟨by linarith only [h₁.1,h₃.1],by linarith only [h₁.2,h₃.2]⟩,
    abs_le.mpr ⟨by linarith only [h₂.1,h₄.1],by linarith only [h₂.2,h₄.2]⟩,?_⟩
  intro u hu
  exact ⟨by linarith only [(abs_le.mp (hf u hu)).1,S.pin u hu],
    by linarith only [(abs_le.mp (hg u hu)).1,S.sourceBound u hu]⟩

end PlanarPins
