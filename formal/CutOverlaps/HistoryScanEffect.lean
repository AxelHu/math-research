import CutOverlaps.HistoryScanClock

/-! The whole derivative acts on the proposed short step by
a single scalar ratio, independent of the derivative of the
remainder. The ratio differs from one by O(‖r‖^p). -/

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

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

def step (φ : A → ℂ → ℂ) (O B₀ : List A) (r : ℂ) (p : ℕ) (d : ℂ) :=
  column φ B₀ (factor φ O r p d)

include g

theorem effect (O B₀ : List A) (p : ℕ) (d : ℂ) (hx : x ∈ I) :
    deriv (W (clock O i p B₀)) x * step φ O B₀ r p d x =
      deriv (W O) (argument φ r p B₀ x) / deriv (W O) 0 * d := by
  rw [step,column,factor,clock_derivative g _ _ _ hx]
  have h := norm_pos_iff.mp (g.large B₀ (g.base.sys.sub hx))
  have j := norm_pos_iff.mp g.base.pos
  field_simp

theorem effect_norm (O B₀ : List A) (p : ℕ) (d : ℂ) (hx : x ∈ I) :
    let v := deriv (W (clock O i p B₀)) x
    let w := step φ O B₀ r p d x
    ‖d‖ ≤ g.data.maximum*(‖v‖*‖w‖) ∧ ‖v‖*‖w‖ ≤ g.data.maximum*‖d‖ := by
  dsimp only
  rw [←norm_mul,effect g _ _ _ _ hx,norm_mul,norm_div]
  have e := g.derivatives O g.center (g.base.sys.sub (argument_in g B₀ p hx))
  have h := g.large O g.center
  refine ⟨?_,mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mpr e.upper) (norm_nonneg _)⟩
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [←mul_div_assoc,le_div_iff₀ h,one_mul]
  exact e.lower

theorem effect_error (O B₀ : List A) (p : ℕ) (d : ℂ) (hx : x ∈ I) :
    ‖deriv (W (clock O i p B₀)) x * step φ O B₀ r p d x - d‖ ≤
      g.data.loss * (‖r‖^p * g.C) * ‖d‖ := by
  have e := g.derivatives O g.center (g.base.sys.sub (argument_in g B₀ p hx))
  have h := g.large O g.center
  rw [effect g _ _ _ _ hx,←sub_one_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_sub_one (norm_pos_iff.mp h),norm_div,div_le_iff₀ h]
  refine e.error.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ?_ g.data.loss_nn) (norm_nonneg _))
  rw [dist_zero_right]
  exact argument_bound g _ _ hx

theorem factor_real (O : List A) (p : ℕ) (one : D = 1) (hd : d.im = 0) :
    (factor φ O r p d).im = 0 := by
  have h := (real_word g one O g.base.zero).2
  rw [factor,←RealMultipliers.ofReal_re_of_im h,
    ←RealMultipliers.ofReal_re_of_im (g.base.real one),
    ←RealMultipliers.ofReal_re_of_im hd,←Complex.ofReal_pow,←Complex.ofReal_mul,
    ←Complex.ofReal_div,Complex.ofReal_im]

end Frame

end CutOverlaps.History.Sets.Scan
