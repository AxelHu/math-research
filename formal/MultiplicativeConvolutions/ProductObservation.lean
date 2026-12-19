import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! The arithmetic-product observation itself. Its scalar derivative
satisfies the required rank condition, and a nonzero absolutely
continuous pushed law carried on the compact arithmetic product implies
positive Lebesgue measure. The general analytic AC theorem is not proved
by this reduction. -/

noncomputable section
open MeasureTheory Metric Set Finset

namespace MultiplicativeConvolutions.ProductObservation

variable {I : Type*} [Fintype I]

def observation (x : I → ℝ) : ℝ := ∏ i,x i

theorem continuous_observation : Continuous (observation (I:=I)) := by
  unfold observation
  fun_prop

private def probe [DecidableEq I] (i : I) (j : I) : ℝ := if j=i then 0 else 1

/-- Setting just the i-th coordinate to zero realizes the coordinate
functional as the derivative of multiplication. -/
theorem derivative_probe [DecidableEq I] (i : I) (v : I → ℝ) :
    fderiv ℝ observation (probe i) v=v i := by
  have e := (hasFDerivAt_finset_prod (𝕜:=ℝ) (u:=Finset.univ) (x:=probe i)).fderiv
  rw [show observation=(fun x : I→ℝ => ∏ j∈Finset.univ,x j) from rfl,e,ContinuousLinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have pr : (∏ j∈Finset.univ.erase i, probe i j)=1 := by
      apply Finset.prod_eq_one
      intro j hj
      exact if_neg ((Finset.mem_erase.mp hj).1)
    simp [pr]
  · intro j _ hj
    have pr : (∏ k∈Finset.univ.erase j, probe i k)=0 := by
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ i⟩)
        (if_pos rfl)
    simp [pr]

/-- This is the scalar maximal-rank condition on the entire domain:
every nonzero linear subspace has some point where the restricted
derivative is surjective onto the line. -/
theorem maximal_rank (V : Submodule ℝ (I→ℝ)) (hV : V≠⊥) :
    ∃ x : I→ℝ, Function.Surjective (fun v : V => fderiv ℝ observation x v.val) := by
  classical
  have ex : ∃ v ∈ V, v≠0 := by
    by_contra! h
    exact hV (V.eq_bot_iff.mpr h)
  obtain ⟨v,hv₁,hv₂⟩ := ex
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
    by_contra! h
    exact hv₂ (funext h)
  refine ⟨probe i,fun y => ?_⟩
  refine ⟨⟨(y/v i) • v,V.smul_mem _ hv₁⟩,?_⟩
  change fderiv ℝ observation (probe i) ((y/v i) • v)=y
  rw [derivative_probe]
  change y/v i*v i=y
  exact div_mul_cancel₀ y hi

/-- The image support reduction for the set version, including the actual
arithmetic product set and a genuinely independent product law. -/
theorem positive_product_of_ac (A : I → Set ℝ) (hA : ∀ i, IsCompact (A i))
    (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (supported : ∀ i, ∀ᵐ x ∂μ i, x∈A i)
    (ac : (Measure.pi μ).map observation≪volume) :
    0<volume (observation '' Set.univ.pi A) := by
  let S := Set.univ.pi A
  let T := observation '' S
  have hT : MeasurableSet T := ((isCompact_univ_pi hA).image continuous_observation).measurableSet
  have hS : Measure.pi μ S=1 := by
    rw [show S=Set.univ.pi A from rfl,Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ => (mem_ae_iff_prob_eq_one (hA i).measurableSet).1 (supported i)
  by_contra! h
  have hv : volume T=0 := nonpos_iff_eq_zero.mp h
  have hu := ac hv
  rw [Measure.map_apply continuous_observation.measurable hT] at hu
  have le_m : Measure.pi μ S≤Measure.pi μ (observation ⁻¹' T) :=
    measure_mono (subset_preimage_image _ _)
  rw [hS,hu] at le_m
  exact one_pos.not_ge le_m

theorem analytic_observation : AnalyticOnNhd ℝ (observation (I:=I)) Set.univ := by
  classical
  intro x _
  have analytic (s : Finset I) : AnalyticAt ℝ (fun y : I→ℝ => ∏ i∈s, y i) x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using analyticAt_const
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((ContinuousLinearMap.proj i : (I→ℝ) →L[ℝ] ℝ).analyticAt x).mul ih
  exact analytic Finset.univ

/-- Passing from nonconstant factors to all factors costs only a
nonzero scalar. This lemma verifies the corresponding AC step. -/
theorem scale_preserves_ac (μ : Measure ℝ) (h : μ≪volume) {c : ℝ} (hc : c≠0) :
    μ.map (fun x => c*x)≪volume := by
  have mp : Measurable (fun x : ℝ => c*x) := measurable_const.mul measurable_id
  have ac : (volume : Measure ℝ).map (fun x => c*x)≪volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).absolutelyContinuous
  apply Measure.AbsolutelyContinuous.mk
  intro s hs he
  have hz := ac he
  rw [Measure.map_apply mp hs] at hz ⊢
  exact h hz

/-- A nonzero constant factor can be dropped from an arithmetic product
under an arbitrary source probability or finite measure. The source
factor need only be almost surely constant. -/
theorem drop_constant_factor {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {X Y : Ω→ℝ} (hY : Measurable Y) {c : ℝ} (hc : c≠0)
    (hX : X=ᵐ[ν] fun _ => c) (h : ν.map Y≪volume) :
    ν.map (fun x => X x*Y x)≪volume := by
  have eq : (fun x => X x*Y x)=ᵐ[ν] fun x => c*Y x := hX.mono fun x hx => by simp [hx]
  rw [Measure.map_congr eq]
  have ee : (fun x => c*Y x)=(fun z => c*z)∘Y := rfl
  have mc : Measurable (fun z : ℝ => c*z) := measurable_const.mul measurable_id
  rw [ee,←Measure.map_map mc hY]
  exact scale_preserves_ac (ν.map Y) h hc

/-- Apply the general scalar analytic criterion without adding
positivity, separation, or arithmetic assumptions to the product map. -/
theorem reduce_scalar_criterion (μ : Measure (I→ℝ))
    (criterion : ∀ f : (I→ℝ)→ℝ, AnalyticOnNhd ℝ f Set.univ →
      (∀ V : Submodule ℝ (I→ℝ), V≠⊥ →
        ∃ x : I→ℝ, Function.Surjective (fun v : V => fderiv ℝ f x v.val)) →
      μ.map f≪volume) :
    μ.map observation≪volume :=
  criterion observation analytic_observation maximal_rank

end MultiplicativeConvolutions.ProductObservation
