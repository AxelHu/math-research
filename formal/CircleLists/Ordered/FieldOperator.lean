import CircleLists.Ordered.SpectralTrace

/-! The direct-integral operator constructed from its measurable fibre action. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (S : ℝ → H →L[ℂ] E) (b : ℝ → ℝ)

variable {ν S b}

def Field.pack (f : Field ν S b) (x : H) : Lp E 2 ν := (f.mem x).toLp _

theorem Field.pack_rep (f : Field ν S b) (x : H) : ∀ᵐ u ∂ν, f.pack x u = S u x :=
  (f.mem x).coeFn_toLp

def Field.linear (f : Field ν S b) : H →ₗ[ℂ] Lp E 2 ν where
  toFun := f.pack
  map_add' x y := by
    apply Lp.ext
    filter_upwards [f.pack_rep (x+y),f.pack_rep x,f.pack_rep y,
      Lp.coeFn_add (f.pack x) (f.pack y)] with u he hx hy ha
    rw [he,ha,Pi.add_apply,hx,hy,map_add]
  map_smul' c x := by
    change f.pack (c • x) = c • f.pack x
    apply Lp.ext
    filter_upwards [f.pack_rep (c • x),f.pack_rep x,Lp.coeFn_smul c (f.pack x)] with u he hx ha
    rw [he,ha,Pi.smul_apply,hx,map_smul]

theorem Field.pack_bound (f : Field ν S b) (x : H) :
    ‖f.linear x‖ ≤ Real.sqrt (∫ u, b u ∂ν) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_integral,mul_pow]
  have hs : (∫ u, b u ∂ν) ≤ Real.sqrt (∫ u, b u ∂ν)^2 := by
    rcases le_total 0 (∫ u, b u ∂ν) with hn|hn
    · exact (Real.sq_sqrt hn).symm.le
    · exact hn.trans (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  rw [←integral_mul_const]
  apply integral_mono_ae (sq_mem ν _) (f.integrable.mul_const _)
  filter_upwards [f.pack_rep x,f.bound] with u hu hb
  change ‖f.pack x u‖^2 ≤ _
  rw [hu]
  exact trace_test hb x

def Field.op (f : Field ν S b) : H →L[ℂ] Lp E 2 ν :=
  f.linear.mkContinuous _ f.pack_bound

theorem Field.spectrum (f : Field ν S b) : Spectrum ν f.op b :=
  from_operator ν f.op S f.integrable f.bound f.pack_rep

end Radial

end CircleLists.Ordered
