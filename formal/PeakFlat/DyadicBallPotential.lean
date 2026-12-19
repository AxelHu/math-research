import PeakFlat.FourierCollision
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! A true difference-ball bound implies a finite averaged dyadic
local mass potential below the given exponent. -/
noncomputable section
namespace PeakFlat.DyadicBallPotential
open MeasureTheory Measure Metric Filter Topology Set
open PeakFlat.FourierCollision
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def radius (n : ℕ) : ℝ := (2:ℝ)^(-(n:ℝ))

def weight (s : ℝ) (n : ℕ) : ℝ := (2:ℝ)^((n:ℝ)*s)

def potential (ν : Measure V) (s : ℝ) (x : V) : ℝ≥0∞ :=
  ∑' n : ℕ,ENNReal.ofReal (weight s n)*ν (closedBall x (radius n))

private theorem measurable_local_mass (ν : Measure V) [IsProbabilityMeasure ν] (r : ℝ) :
    Measurable fun x : V=>ν (closedBall x r) := by
  let U : Set (V×V) := {x | dist x.2 x.1≤r}
  have hU : MeasurableSet U :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left hU

theorem pair_volume_integral (ν : Measure V) [IsProbabilityMeasure ν] (r : ℝ) :
    ∫⁻ x : V,ν (closedBall x r) ∂ν=differenceLaw ν (closedBall (0:V) r) := by
  let U : Set (V×V) := {x | dist x.2 x.1≤r}
  have hU : MeasurableSet U :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have he : (fun x : V×V=>x.1-x.2) ⁻¹' closedBall (0:V) r=U := by
    ext x
    rw [mem_preimage,mem_closedBall_zero_iff]
    change ‖x.1-x.2‖≤r ↔ dist x.2 x.1≤r
    rw [dist_comm x.2 x.1,dist_eq_norm]
  rw [differenceLaw,Measure.map_apply (by fun_prop) measurableSet_closedBall,he,
    Measure.prod_apply hU]
  rfl

theorem potential_measurable (ν : Measure V) [IsProbabilityMeasure ν] (s : ℝ) :
    Measurable (potential ν s) :=
  Measurable.ennreal_tsum (fun n=>(measurable_local_mass ν (radius n)).const_mul _)

theorem radius_pos (n : ℕ) : 0<radius n := Real.rpow_pos_of_pos (by norm_num) _

theorem radius_le_one (n : ℕ) : radius n≤1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n))

theorem weight_radius_cancel (s : ℝ) (n : ℕ) : weight s n*(radius n)^s=1 := by
  unfold weight radius
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_add (by norm_num),
    show (n:ℝ)*s+(-(n:ℝ))*s=0 by ring,Real.rpow_zero]

theorem finite_dyadic_potential (ν : Measure V) [IsProbabilityMeasure ν] {s t C : ℝ} (hst : s<t)
    (hC : 0≤C) (hBall : ∀ r∈Ioc (0:ℝ) 1,
      (differenceLaw ν).real (closedBall (0:V) r)≤C*r^t) :
    (∫⁻ x,potential ν s x ∂ν)<⊤ := by
  let q := (2:ℝ)^(s-t)
  have hq : 0<q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst)
  have hm (n : ℕ) : AEMeasurable (fun x : V=>ENNReal.ofReal (weight s n)*ν (closedBall x (radius n))) ν :=
    ((measurable_local_mass ν (radius n)).const_mul _).aemeasurable
  have hV (n : ℕ) :
      differenceLaw ν (closedBall (0:V) (radius n))≤ENNReal.ofReal (C*(radius n)^t) := by
    have H := ENNReal.ofReal_le_ofReal (hBall (radius n) ⟨radius_pos n,radius_le_one n⟩)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at H
  have hT (n : ℕ) : weight s n*(C*(radius n)^t)=C*q^n := by
    dsimp [q,weight,radius]
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      mul_left_comm,←Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (n:ℝ)*s+(-(n:ℝ))*t=(s-t)*(n:ℝ) by ring]
  unfold potential
  rw [lintegral_tsum hm]
  refine (ENNReal.tsum_le_tsum (g:=fun n=>ENNReal.ofReal (C*q^n)) (fun n=>?_)).trans_lt ?_
  · rw [lintegral_const_mul _ (measurable_local_mass ν (radius n)),pair_volume_integral]
    refine (mul_le_mul_right (hV n) _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (show 0≤weight s n from Real.rpow_nonneg (by norm_num) _),hT]
  · rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg hC (pow_nonneg hq.le n))
      ((summable_geometric_of_lt_one hq.le hq₁).mul_left C)]
    exact ENNReal.ofReal_lt_top

theorem dyadic_potential_ae_finite (ν : Measure V) [IsProbabilityMeasure ν] {s t C : ℝ}
    (hst : s<t) (hC : 0≤C) (hBall : ∀ r∈Ioc (0:ℝ) 1,
      (differenceLaw ν).real (closedBall (0:V) r)≤C*r^t) :
    ∀ᵐ x ∂ν,potential ν s x<⊤ :=
  ae_lt_top (potential_measurable ν s) (finite_dyadic_potential ν hst hC hBall).ne

#print axioms finite_dyadic_potential
end PeakFlat.DyadicBallPotential
