import PlanarPins.RampExample

/-! All three profiles come from explicit capped broken lines. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


namespace Example
namespace Range

variable {t u : ℝ} (R : Range t u)
include R

theorem nonneg : 0 ≤ t := by linarith only [R.above]
theorem upper : t ≤ 1 := by linarith only [R.below]
theorem end_le : u ≤ 1 := by linarith only [R.finish]

theorem cap_le : endPay t u ≤ t := by
  have hw : 0 ≤ bend t := by unfold bend stop; linarith only [R.above]
  have hs := mul_le_mul_of_nonneg_left R.end_le hw
  unfold endPay bend stop
  unfold bend stop at hs
  linarith only [hs]

theorem time_bounds : u ≤ endTime t u ∧ endTime t u ≤ 1 := by
  have h₀ : 0 ≤ stop t := by unfold stop; linarith only [R.above]
  have h₁ : stop t ≤ 1 := by unfold stop; linarith only [R.upper]
  have hw : endTime t u = u+(1-u)*stop t := by
    unfold endTime endPay bend stop
    ring
  have hu := sub_nonneg.mpr R.end_le
  exact ⟨by linarith only [hw,mul_nonneg hu h₀],
    by linarith only [hw,mul_le_mul_of_nonneg_left h₁ hu]⟩

theorem cap_ge : t*u ≤ endPay t u := by
  have hw := R.time_bounds.1
  unfold endTime at hw
  linarith only [hw]

theorem kappa : Profile 2 t (pin t u) :=
  ramp_profile R.nonneg le_rfl (by linarith only [R.upper]) R.start

theorem cost : Profile 1 (endPay t u) (pay t u) :=
  ramp_profile ((mul_nonneg R.nonneg R.start).trans R.cap_ge) R.cap_le R.upper R.start

theorem cost_last : pay t u 1 = endPay t u := by
  unfold pay
  rw [ramp_right R.upper R.end_le,min_eq_left]
  have hh := R.time_bounds.2
  unfold endTime at hh
  linarith only [hh]

theorem space_last : space t u 1 = 1-endPay t u := by simp [space,R.cost.zero]

theorem conditional : Profile 2 0 (space t u) := by
  constructor
  · simp [space,R.cost_last]
  · intro x hx
    have hs := R.cost.slope (reflect hx).1 (reflect hx).2 le_rfl
    rw [R.cost_last] at hs
    unfold space
    linarith only [hs]
  · intro x hx y hy hxy
    have hs := R.cost.slope (x:=1-y) (y:=1-x) (reflect hy).1
      (sub_le_sub_left hxy 1) (reflect hx).2
    unfold space
    linarith only [hs]
  · intro x y hx hxy hy
    unfold space
    linarith only [hxy,R.cost.mono (reflect ⟨hx.trans hxy,hy⟩) (reflect ⟨hx,hxy.trans hy⟩)
      (sub_le_sub_left hxy 1)]

theorem original : Profile 2 (source t-bend t*u) (mass t u) := by
  have he : source t-bend t*u = 2-endPay t u := by unfold source endPay stop; ring
  constructor
  · simp [mass,R.conditional.zero]
  · intro x hx
    rw [he]
    unfold mass space
    linarith only [R.cost.floor (1-x) (reflect hx)]
  · intro x hx y hy hxy
    exact add_le_add hxy (R.conditional.mono hx hy hxy)
  · intro x y hx hxy hy
    unfold mass space
    linarith only [R.cost.mono (reflect ⟨hx.trans hxy,hy⟩) (reflect ⟨hx,hxy.trans hy⟩)
      (sub_le_sub_left hxy 1)]

theorem value : mass t u 1 = source t-bend t*u := by
  rw [mass,R.space_last]
  unfold source endPay stop
  ring

omit R in
theorem distance (t u : ℝ) : Distance (mass t u) (space t u) := by
  intro y _
  unfold mass
  linarith

end Range
end Example

end PlanarPins
