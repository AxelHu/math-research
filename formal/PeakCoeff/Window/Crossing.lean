import PeakCoeff.Window.Arc
import PeakCoeff.Window.SineBounds

/-! A single crossing on a fibre. The perturbation is an arbitrary
Lipschitz function of constant at most 1/(s-1). -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def observable (δ x : ℝ) := cos (x+δ)
def candidate (δ : ℝ) (V : ℝ → ℝ) (x : ℝ) := observable δ x + V x
def difference (s : ℕ) (δ : ℝ) (V : ℝ → ℝ) (t : ℝ) :=
  candidate δ V (t-δ-edge s) - candidate δ V (t-δ+edge s)

def SmallLip (s : ℕ) (V : ℝ → ℝ) := ∀ x y, |V x - V y| ≤ rate s * |x-y|

theorem diff_eq (s : ℕ) (δ : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    difference s δ V t =
      2*sin (edge s)*sin t + V (t-δ-edge s) - V (t-δ+edge s) := by
  unfold difference candidate observable
  rw [show t-δ-edge s+δ=t-edge s by ring,show t-δ+edge s+δ=t+edge s by ring,
    cos_sub,cos_add]
  ring

variable {s : ℕ} {V : ℝ → ℝ} (hs : 3≤s)
include hs

theorem scale_margin : rate s < 2/3*sin (edge s) := by
  have hp := sub_pos.mpr (large hs)
  have hb := edge_pos hs
  have ht := edge_third hs
  have he := sine_chord hb.le ht
  rw [rate,div_lt_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right he hp.le,edge_eq hs,ht,pi_gt_three]

theorem fibred_cos {x : ℝ} (hx : x∈Icc (π/4) (π-edge s)) :
    rate s * (2*edge s) < 2*sin (edge s)*sin x := by
  have hb := edge_pos hs
  have he := sine_far hb (edge_third hs) hx.1 hx.2
  have hp := sin_pos_of_pos_of_lt_pi hb (by linarith [edge_third hs,pi_pos])
  linarith only [mul_lt_mul_of_pos_right (scale_margin hs) hb,
    mul_le_mul_of_nonneg_left he hp.le]

variable (hv : SmallLip s V)
include hv

theorem increasing (δ : ℝ) : StrictMonoOn (difference s δ V) (Icc (-(π/4)) (π/4)) := by
  intro x hx y hy hxy
  rw [diff_eq,diff_eq]
  have hl (u : ℝ) : |V (x+u)-V (y+u)|≤rate s*(y-x) := by
    simpa only [add_sub_add_right_eq_sub,abs_of_nonpos (sub_nonpos.mpr hxy.le),neg_sub]
      using hv (x+u) (y+u)
  have hp := sin_pos_of_pos_of_lt_pi (edge_pos hs) (by linarith [edge_third hs,pi_pos])
  have h₁ := (abs_le.mp (hl (-δ-edge s))).2
  have h₂ := (abs_le.mp (hl (-δ+edge s))).1
  rw [show x+(-δ-edge s) = x-δ-edge s by ring,show y+(-δ-edge s)=y-δ-edge s by ring] at h₁
  rw [show x+(-δ+edge s) = x-δ+edge s by ring,show y+(-δ+edge s)=y-δ+edge s by ring] at h₂
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right (scale_margin hs) (sub_pos.mpr hxy),
    mul_le_mul_of_nonneg_left (sine_secant hx.1 hxy.le hy.2) hp.le]

theorem perturbation (δ t : ℝ) :
    |V (t-δ-edge s) - V (t-δ+edge s)|≤rate s*(2*edge s) := by
  have hh := hv (t-δ-edge s) (t-δ+edge s)
  rw [show t-δ-edge s - (t-δ+edge s)= -(2*edge s) by ring,
    abs_neg,abs_of_pos (mul_pos (by norm_num) (edge_pos hs))] at hh
  exact hh

theorem cross {δ u : ℝ} (hu : u∈Icc (-(π/4)) (π/4)) (he : difference s δ V u=0) :
    (∀ t, u<t → t≤π-edge s → 0<difference s δ V t) ∧
    (∀ t, -π+edge s≤t → t<u → difference s δ V t<0) := by
  constructor
  · intro t ht ht'
    rcases le_total t (π/4) with hl|hl
    · exact he ▸ (increasing hs hv δ hu ⟨hu.1.trans ht.le,hl⟩ ht)
    rw [diff_eq]
    linarith only [(abs_le.mp (perturbation hs hv δ t)).1,fibred_cos hs ⟨hl,ht'⟩]
  · intro t ht ht'
    rcases le_total (-(π/4)) t with hl|hl
    · exact he ▸ (increasing hs hv δ ⟨hl,ht'.le.trans hu.2⟩ hu ht')
    have hh := fibred_cos hs (x:=-t) ⟨by linarith,by linarith⟩
    rw [sin_neg] at hh
    rw [diff_eq]
    linarith only [(abs_le.mp (perturbation hs hv δ t)).2,hh]

end PeakWindow
