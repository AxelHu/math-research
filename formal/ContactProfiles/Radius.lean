import ContactProfiles.Section
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The norm on perturbations vanishing at the old zero and its dual radius. -/

noncomputable section
open Set

namespace ContactProfiles.Section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data for the sharp comparison. The distinguished perturbation is the
constant function one. Its ambient norm can be arbitrary. -/
structure Anchor (S : Section X E) where
  r : X
  zero : S.F r = 0
  unique : ∀ x, S.F x = 0 → x = r
  e : E
  one : ∀ x, S.A x e = 1

section PulledNorm

variable (S : Section X E) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pullNorm (j : Y →L[ℝ] E) (x : X) : ℝ := ‖(S.A x).comp j‖

theorem pullNorm_nonneg (j : Y →L[ℝ] E) (x : X) : 0 ≤ S.pullNorm j x :=
  norm_nonneg _

theorem continuous_pullNorm (j : Y →L[ℝ] E) : Continuous (S.pullNorm j) :=
  (S.continuous_A.clm_comp (continuous_const (y := j))).norm

theorem eval_le_pullNorm (j : Y →L[ℝ] E) (x : X) (p : Y) :
    ‖S.A x (j p)‖ ≤ S.pullNorm j x * ‖p‖ :=
  ((S.A x).comp j).le_opNorm p

theorem pullNorm_le (j : Y →L[ℝ] E) {x : X} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ p : Y, ‖p‖ = 1 → ‖S.A x (j p)‖ ≤ C) :
    S.pullNorm j x ≤ C :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hC hu

end PulledNorm

namespace Anchor

variable {S : Section X E} (a : Anchor S)

/-- Intrinsic perturbation space with the restricted norm. -/
abbrev directions : Submodule ℝ E := (S.A a.r).toLinearMap.ker

def radius (x : X) : ℝ := S.pullNorm (Y := a.directions) a.directions.subtypeL x

theorem radius_nonneg (x : X) : 0 ≤ a.radius x :=
  S.pullNorm_nonneg (Y := a.directions) a.directions.subtypeL x

theorem continuous_radius : Continuous a.radius :=
  S.continuous_pullNorm (Y := a.directions) a.directions.subtypeL

theorem eval_le (x : X) (p : E) (hp : S.A a.r p = 0) :
    ‖S.A x p‖ ≤ a.radius x * ‖p‖ :=
  S.eval_le_pullNorm (Y := a.directions) a.directions.subtypeL x ⟨p, hp⟩

/-- One-sided tests suffice since the directions are symmetric. -/
theorem radius_le {x : X} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ p : E, S.A a.r p = 0 → ‖p‖ = 1 → -(S.A x p) ≤ C) :
    a.radius x ≤ C := by
  apply S.pullNorm_le (Y := a.directions) a.directions.subtypeL hC
  intro p hp
  have hr : S.A a.r (p : E) = 0 := p.property
  have hn : ‖(p : E)‖ = 1 := hp
  change ‖S.A x (p : E)‖ ≤ C
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact neg_le.mp (hu p hr hn)
  · have hh := hu (-(p : E)) (by rw [map_neg, hr, neg_zero]) (by rw [norm_neg, hn])
    rwa [map_neg, neg_neg] at hh

theorem radius_zero : a.radius a.r = 0 := by
  refine le_antisymm (a.radius_le le_rfl ?_) (a.radius_nonneg _)
  intro p hp _
  rw [hp, neg_zero]

/-- Maximal displacement on the height sublevel. -/
def H (b : ℝ) : ℝ := sSup (a.radius '' {x | S.F x ≤ b})

theorem H_le {b C : ℝ} (hb : 0 ≤ b) (h : ∀ x, S.F x ≤ b → a.radius x ≤ C) :
    a.H b ≤ C := by
  refine csSup_le (s := a.radius '' {x | S.F x ≤ b}) ⟨_, a.r, a.zero.le.trans hb, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

variable [CompactSpace X]

theorem radius_le_H {x : X} {b : ℝ} (hx : S.F x ≤ b) : a.radius x ≤ a.H b :=
  le_csSup (s := a.radius '' {x | S.F x ≤ b})
    ((isClosed_le S.continuous_F continuous_const).isCompact.image a.continuous_radius).bddAbove
    ⟨x, hx, rfl⟩

theorem H_attained {b : ℝ} (hb : 0 ≤ b) : ∃ x, S.F x ≤ b ∧ a.radius x = a.H b :=
  ((isClosed_le S.continuous_F continuous_const).isCompact.image a.continuous_radius).sSup_mem
    ⟨_, a.r, a.zero.le.trans hb, rfl⟩

theorem H_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ a.H b :=
  (a.radius_nonneg _).trans (a.radius_le_H (a.zero.le.trans hb))

end Anchor
end ContactProfiles.Section
