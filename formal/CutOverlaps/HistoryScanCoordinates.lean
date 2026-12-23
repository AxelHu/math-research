import CutOverlaps.HistoryScanTwo

/-! Resolve in the ordered basis (r,1), rather than (1,1/r).
In the real case the first coefficient is identically zero,
and the resolution identity is needed only on the support. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

def first (r z : ℂ) := z.im/r.im

def second (r z : ℂ) := z.re - first r z * r.re

def angle (r : ℂ) := 1 + |r.im|⁻¹

theorem angle_pos (r : ℂ) : 0 < angle r := by
  unfold angle
  positivity

theorem resolve (real : r.im = 0 → z.im = 0) :
    (first r z:ℂ)*r + second r z = z := by
  apply Complex.ext
  · simp [second]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    zero_mul,add_zero,first]
  by_cases e : r.im = 0
  · rw [e,real e,zero_div,zero_mul]
  exact div_mul_cancel₀ _ e

theorem first_le (r z : ℂ) : |first r z| ≤ |r.im|⁻¹*‖z‖ := by
  rw [first,abs_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)

theorem second_le (small : ‖r‖ ≤ 1) (z : ℂ) : |second r z| ≤ angle r * ‖z‖ := by
  have h := (Complex.abs_re_le_norm r).trans small
  unfold second angle
  rw [add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (first_le _ _)

def controlled (r : ℂ) (f : ℂ → ℝ) : Prop :=
  (∀ z, |f z| ≤ angle r * ‖z‖) ∧ ∀ x y, |f x - f y| ≤ angle r * dist x y

theorem first_controlled (r : ℂ) : controlled r (first r) := by
  have h (z : ℂ) : |first r z| ≤ angle r * ‖z‖ := by
    refine (first_le r z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨h,fun x y => ?_⟩
  rw [dist_eq_norm,first,first,←sub_div,←Complex.sub_im]
  exact h _

theorem second_controlled (small : ‖r‖ ≤ 1) : controlled r (second r) := by
  refine ⟨second_le small,fun x y => ?_⟩
  rw [dist_eq_norm,show second r x - second r y = second r (x-y) by
    simp only [second,first,Complex.sub_re,Complex.sub_im]
    ring]
  exact second_le small _

end Frame

end CutOverlaps.History.Sets.Scan
