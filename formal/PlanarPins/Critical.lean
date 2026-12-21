import PlanarPins.UniformShape
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact exponents from the full critical line, with the strict Frostman slack. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


structure Line (t : ℝ) : Prop where
  lower : 1/2 < t
  upper : t < 2

def margin (t : ℝ) := min (rho t) (bend t)
def xi (t : ℝ) := margin t^2/(10000*rho t)
def eta (t : ℝ) := xi t/100
def loss (t : ℝ) := eta t*bend t/20
def claimed (t : ℝ) := bend t*margin t^2/(25000000*rho t)
def momentOrder (t : ℝ) : ℕ := ⌈700*rho t/margin t⌉₊+2

theorem common_case : claimed (5/4) = 1/200000000 := by
  norm_num [claimed,margin,rho,bend,stop]

namespace Line

variable {t : ℝ} (H : Line t)
include H

theorem b : 0 < rho t := by unfold rho; linarith only [H.upper]
theorem w : 0 < bend t := by unfold bend stop; linarith only [H.lower]
theorem m : 0 < margin t := lt_min H.b H.w
theorem x : 0 < xi t := div_pos (pow_pos H.m _) (mul_pos (by norm_num) H.b)
theorem y : 0 < eta t := div_pos H.x (by norm_num)

omit H in
theorem m_le : margin t ≤ 1/3 := by
  have h₁ : margin t ≤ rho t := min_le_left _ _
  have h₂ : margin t ≤ bend t := min_le_right _ _
  unfold rho at h₁
  unfold bend stop at h₂
  linarith only [h₁,h₂]

theorem x_le : xi t ≤ margin t/10000 := by
  unfold xi
  apply (div_le_iff₀ (mul_pos (by norm_num) H.b)).2
  have h : margin t ≤ rho t := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right h H.m.le]

theorem y_le : eta t ≤ 1 := by
  unfold eta
  linarith only [H.x_le,m_le (t:=t)]

theorem strict : 0 < claimed t ∧ claimed t < loss t ∧ loss t < 1/8 := by
  have he : 5*claimed t = 4*loss t := by
    unfold claimed loss eta xi
    ring
  have hp : 0 < loss t := div_pos (mul_pos H.y H.w) (by norm_num)
  have hw : bend t ≤ 1 := by unfold bend stop; linarith only [H.upper]
  unfold loss at hp he ⊢
  exact ⟨by linarith only [hp,he],by linarith only [hp,he],
    by linarith only [hw,mul_le_mul_of_nonneg_right H.y_le H.w.le]⟩

theorem intrinsic : 1 < source t-loss t ∧ 1/2 < t-loss t ∧
    2 < (source t-loss t)+(t-loss t) := by
  have hx : margin t ≤ rho t := min_le_left _ _
  have hy : margin t ≤ bend t := min_le_right _ _
  have hw : bend t ≤ 1 := by unfold bend stop; linarith only [H.upper]
  have h : loss t ≤ margin t/20000000 := by
    unfold loss
    have h' := mul_le_mul_of_nonneg_left hw H.y.le
    unfold eta at h' ⊢
    linarith only [h',H.x_le]
  unfold bend stop at hy
  unfold rho at hx
  unfold source
  exact ⟨by linarith only [H.m,h,hx],by linarith only [H.m,h,hy],
    by linarith only [H.m,h,hy]⟩

theorem stable {f g X : ℝ → ℝ}
    (F : Profile 2 (t-loss t) f) (G : Profile 2 (source t-loss t) g) (Y : Profile 2 0 X)
    (A : Segments f X) (B : Sampled g X) : CloseShape t (2*eta t/3) f g X :=
  finite_tolerance H.lower H.upper.le (H.strict.1.le.trans H.strict.2.1.le) H.y_le
    (by unfold loss; linarith) F G Y A B

end Line

end PlanarPins
