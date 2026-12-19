import ObservedBands.ShiftEnergy.Local
import ObservedBands.ShiftEnergy.Tangent

/-! Directional derivatives use only the d normalized first moments
of the input weight. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Finset Visible PeakFlat.LowPassSchwartz
open scoped RealInnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
  {Q : ℝ}

def coordinate (Q : ℝ) (u v : V) := (↑(2*π*Q*⟪u,v⟫):ℂ)*Complex.I

theorem coordinate_norm (hq : 0<Q) {u : V} (hu : ‖u‖=1) (v : V) :
    ‖coordinate Q u v‖ ≤ 2*π*Q*‖v‖ := by
  rw [coordinate,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0<2*π*Q)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm u v).trans_eq (by rw [hu,one_mul]))
    (by positivity)

theorem tangent_sum (b : OrthonormalBasis ι ℝ V) (hq : 0<Q) (f : V → ℂ) (v x : V) :
    tangent f v x = ∑ i, coordinate Q (b i) v * moment Q (b i) f x := by
  have he (i : ι) : coordinate Q (b i) v*moment Q (b i) f x =
      (f x*↑(2*π)*Complex.I)*↑(⟪x,b i⟫*⟪b i,v⟫) := by
    unfold coordinate moment
    push_cast
    have hh : (Q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
    field_simp
  simp_rw [he]
  rw [←mul_sum,←Complex.ofReal_sum,b.sum_inner_mul_inner,tangent,multiplier]
  push_cast
  ring

variable [MeasurableSpace V] [BorelSpace V]
  {ν : Measure V} [IsFiniteMeasure ν] {f : V → ℂ} {E : Set V}

theorem derivative_sum (b : OrthonormalBasis ι ℝ V)
    (hf : Good ν f) (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (v ξ : V) :
    transform ν (tangent f v) ξ =
      ∑ i, coordinate Q (b i) v*transform ν (moment Q (b i) f) ξ := by
  have hi (i : ι) := ((hf.normalized hq hs (b.norm_eq_one i)).modulate ξ).integrable.const_mul
    (coordinate Q (b i) v)
  unfold transform
  simp_rw [tangent_sum b hq f v,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

def slope (b : OrthonormalBasis ι ℝ V) (Q : ℝ) (ν : Measure V) (E : Set V)
    (f : V → ℂ) (ξ : V) :=
  2*π*Q*∑ i, height ν E (moment Q (b i) f) ξ

theorem derivative_bound (b : OrthonormalBasis ι ℝ V)
    (hf : Good ν f) (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (v ξ : V) {w : V} (hw : w∈E) :
    ‖transform ν (tangent f v) (ξ+w)‖ ≤ slope b Q ν E f ξ*‖v‖ := by
  rw [derivative_sum b hf hq hs,slope,mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  have hm := hf.normalized hq hs (b.norm_eq_one i)
  refine (mul_le_mul (coordinate_norm hq (b.norm_eq_one i) v)
    (le_height hm ξ hw) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end ShiftEnergy
