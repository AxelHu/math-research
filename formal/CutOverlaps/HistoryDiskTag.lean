import CutOverlaps.HistoryCylinderStamp
import CutOverlaps.HistoryDiskCancel

/-! Five real bins suffice in the plane, including orientation.
They are attached to the short, marked part, independently of
the two long sides of a row. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Cylinder
variable {δ H t : ℝ} {x y : ℂ}

abbrev Stamp (n : ℕ) := (Bin n × Bin n) × (Bin n × Bin n) × Bin n

def two (n : ℕ) (H t : ℝ) (z : ℂ) :=
  (bucket n H t z.re,bucket n H t z.im)

def unitVec (x : ℂ) : ℂ := x / (‖x‖:ℂ)

def record (n : ℕ) (H t : ℝ) (f : ℂ → ℂ) : Stamp n :=
  (two n H t (f 0), two n H t (unitVec (deriv f 0)),bucket n H t (Real.log ‖deriv f 0‖))

def Tagged (f g : ℂ → ℂ) (δ : ℝ) :=
  ‖f 0 - g 0‖ ≤ δ ∧ ‖deriv f 0 - deriv g 0‖ ≤ δ * ‖deriv f 0‖

def Limit (f : ℂ → ℂ) (H : ℝ) (n : ℕ) :=
  ‖f 0‖ ≤ H*n ∧ 0 < ‖deriv f 0‖ ∧ |Real.log ‖deriv f 0‖| ≤ H*n

theorem unitVec_norm (p : 0 < ‖x‖) : ‖unitVec x‖ = 1 := by
  rw [unitVec,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']

theorem two_close (pt : 0 < t) (high : 2*H ≤ t*n)
    (hx : ‖x‖ ≤ H*n) (hy : ‖y‖ ≤ H*n) (eq : two n H t x = two n H t y) :
    ‖x-y‖ ≤ 2*t := by
  obtain ⟨re,im⟩ := Prod.mk.inj eq
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add
    (bucket_near pt high ((Complex.abs_re_le_norm _).trans hy)
      ((Complex.abs_re_le_norm _).trans hx) re.symm)
    (bucket_near pt high ((Complex.abs_im_le_norm _).trans hy)
      ((Complex.abs_im_le_norm _).trans hx) im.symm)

theorem phase_close (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (vec : ‖unitVec x-unitVec y‖ ≤ δ/2)
    (len : |‖y‖ - ‖x‖| ≤ δ/2*‖x‖) : ‖x-y‖ ≤ δ*‖x‖ := by
  have back (w : ℂ) (p : 0 < ‖w‖) : (‖w‖:ℂ)*unitVec w = w := by
    rw [unitVec,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  have split : x-y = (‖x‖:ℂ)*(unitVec x-unitVec y) -
      ((‖y‖:ℂ) - (‖x‖:ℂ))*unitVec y := by
    rw [mul_sub,sub_mul,back _ hx,back _ hy]
    ring
  rw [split]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,unitVec_norm hy,mul_one,←Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx]
  exact (add_le_add (mul_le_mul_of_nonneg_left vec hx.le) len).trans_eq (by ring)


end CutOverlaps.History.Disks
