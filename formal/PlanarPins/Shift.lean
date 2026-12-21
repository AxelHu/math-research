import PlanarPins.Interface

/-! Recenter the first-hit search by an affine extension to the left of the last credit crossing. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


/-- Retain the debt on [u,1] and continue to the left with slope one.
The original first-hit lemma can be used without changing clocks. -/
def ramped (f : ℝ → ℝ) (u x : ℝ) := debt f 1 (max u x) + x - max u x

variable {t u v a y : ℝ} {f X : ℝ → ℝ}

theorem right_ramp (f : ℝ → ℝ) (hy : u ≤ y) :
    ramped f u y = debt f 1 y := by rw [ramped,max_eq_right hy,add_sub_cancel_right]

theorem left_ramp (f : ℝ → ℝ) (hy : y ≤ u) :
    ramped f u y = debt f 1 u + y - u := by rw [ramped,max_eq_left hy]

theorem ramp_cont (F : Profile 2 t f) (hu : u ∈ Icc (0:ℝ) 1) :
    ContinuousOn (ramped f u) (Icc 0 1) := by
  have hc : ContinuousOn (fun x : ℝ => max u x) (Icc 0 1) := (continuous_const.max continuous_id).continuousOn
  exact (((F.debt_cont 1).comp hc (fun _ hx => ⟨hu.1.trans (le_max_left _ _),
    max_le hu.2 hx.2⟩)).add continuousOn_id).sub hc

def Crossing (f X : ℝ → ℝ) (u : ℝ) :=
  IsGreatest {x | x ∈ Icc (0:ℝ) 1 ∧ f x ≤ credit X x} u

theorem Crossing.point (h : Crossing f X u) : u ∈ Icc (0:ℝ) 1 := h.1.1
theorem Crossing.value (h : Crossing f X u) : f u ≤ credit X u := h.1.2

theorem credit_zero (X : ℝ → ℝ) : credit X 0 = 0 := by simp [credit]

namespace Steps

variable (S : Steps t f X)
include S

theorem credit_one : credit X 1 = 1-X 1 := by simp [credit,S.space.zero]

theorem credit_cap (hv : v ∈ Icc (0:ℝ) 1) : credit X v ≤ v := by
  unfold credit
  linarith only [S.space.mono (reflect hv) ⟨zero_le_one,le_rfl⟩ (reflect hv).2]

theorem crossing : ∃ u, Crossing f X u := by
  have hc : ContinuousOn (credit X) (Icc 0 1) :=
    (continuousOn_id.add (S.space.cont.comp (continuousOn_const.sub continuousOn_id)
      (fun _ hx => reflect hx))).sub continuousOn_const
  have hk : IsCompact {x | x ∈ Icc (0:ℝ) 1 ∧ f x ≤ credit X x} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le S.pin.cont hc) (fun _ hx => hx.1)
  exact hk.exists_isGreatest ⟨0,⟨le_rfl,zero_le_one⟩,by rw [S.pin.zero,credit_zero]⟩

/-- A new debt minimum on a short post-crossing interval would force
the credit curve to catch the pin again. -/
theorem no_new_low (c : Crossing f X u) (huy : u < y) (hy : y ≤ 1)
    (hr : 2*y ≤ 1+u) (hm : ∀ a ∈ Icc u y, debt f 1 y ≤ debt f 1 a) : False := by
  have hl : f y-f u ≤ L f 1 u y := by
    apply L_lower S.pin c.point.1 huy.le hy
    intro z hz
    have he := hm z hz
    unfold debt at he
    linarith only [he]
  have hg := S.step c.point.1 huy hy hr
  exact huy.not_ge (c.2 ⟨⟨c.point.1.trans huy.le,hy⟩,
    by linarith only [hg,hl,c.value]⟩)

theorem left_min (c : Crossing f X u) (huy : u ≤ y) (hy : y ≤ 1)
    (hr : 2*y ≤ 1+u) : debt f 1 u ≤ debt f 1 y := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huy)
    ((S.pin.debt_cont 1).mono (Icc_subset_Icc c.point.1 hy))
  rcases hz.1.eq_or_lt with h|h
  · rw [h]; exact hm ⟨huy,le_rfl⟩
  · exact (S.no_new_low c h (hz.2.trans hy) (by linarith only [hr,hz.2])
      (fun _ hx => hm ⟨hx.1,hx.2.trans hz.2⟩)).elim

end Steps

end PlanarPins
