import ConditionalPowers.GPExceptionalTopology
import ConditionalPowers.GPWords
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! For almost every angle, each fixed quantitative non-concentration
test which is satisfied initially is satisfied at arbitrarily late
tail directions. -/

noncomputable section
namespace ConditionalPowers.GPRotationRecurrence

open Set Function Filter Topology MeasureTheory Real GaussianPins
open scoped ENNReal
open GPWords GPExceptionalTopology

local instance period_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
private abbrev Torus := AddCircle (2 * π)

private theorem lift_ae (p : Torus → Prop) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ θ : ℝ, p (θ : Torus) := by
  let I := fun n : ℤ => Ioc ((n : ℝ)-1) ((n : ℝ)-1+2*π)
  have cover : ⋃ n, I n = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌈x⌉,?_,?_⟩
    · linarith [Int.ceil_lt_add_one x]
    linarith [Int.le_ceil x,Real.two_le_pi]
  have main : ∀ᵐ θ : ℝ ∂(volume.restrict (⋃ n, I n)), p (θ : Torus) := by
    refine (ae_restrict_iUnion_iff _ _).mpr fun n => ?_
    exact (AddCircle.measurePreserving_mk (2*π) ((n:ℝ)-1)).quasiMeasurePreserving.ae h
  rw [cover,Measure.restrict_univ] at main
  exact main

theorem returns (A : Set Circle) (closed : IsClosed A) :
    ∀ᵐ θ : ℝ, Circle.exp θ ∈ A →
      ∃ᶠ n in atTop, Circle.exp θ * spin n ∈ A := by
  let e : Torus ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity : 2*π ≠ 0)
  let u := e.symm (tiny.unit⁻¹)
  let F : Torus → Torus := (· + u)
  have meas : MeasurableSet (e ⁻¹' A) := (closed.preimage e.continuous).measurableSet
  have invariant : MeasurePreserving F volume volume := measurePreserving_add_right volume u
  have recurs := invariant.conservative.ae_mem_imp_frequently_image_mem
    (meas.nullMeasurableSet (μ:=volume))
  have step (x : Torus) : e (F x) = e x * tiny.unit⁻¹ := by
    have eq : e (x + u) = e x * e u := by
      simp only [e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
    exact eq.trans (congrArg (e x * ·) (e.apply_symm_apply _))
  have iter (x : Torus) (n : ℕ) : e (F^[n] x) = e x * spin n := by
    induction n with
    | zero => simp [spin]
    | succ n ih =>
      rw [Function.iterate_succ_apply',step,ih,mul_assoc]
      exact congrArg (e x * ·) (pow_succ _ _).symm
  have angular (θ : ℝ) : e (θ : Torus) = Circle.exp θ := by
    unfold e
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
      div_self (by positivity : 2*π ≠ 0),one_mul]
  filter_upwards [lift_ae _ recurs] with θ h hθ
  have mem : (θ : Torus) ∈ e ⁻¹' A := by
    change e (θ : Torus) ∈ A
    rwa [angular]
  apply (h mem).mono
  intro n hn
  change e (F^[n] (θ : Torus)) ∈ A at hn
  rw [iter,angular] at hn
  exact hn

/-- A uniform lower bound on lengths of full-measure sets will be
available along this subsequence of scales. -/
def frequent (v : Circle) : Prop :=
  ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ n in atTop, v * spin n ∉ near δ

def shared (v : Circle) := (OriginalSharpGP.sigma v ⊓ volume) univ

theorem shared_pos {v : Circle} (h : v ∉ singular) : 0 < shared v := by
  apply pos_iff_ne_zero.mpr
  intro zero
  apply h
  rw [singular,mem_setOf_eq,Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  exact Measure.measure_univ_eq_zero.mp zero

theorem shared_bound {v : Circle} {δ : ℝ≥0∞} (h : v ∈ near δ) : shared v ≤ δ + δ := by
  obtain ⟨A,U,_,op,inside,loss,small⟩ := h
  have pre : project v ⁻¹' Uᶜ ⊆ Aᶜ := compl_subset_compl.mpr (image_subset_iff.mp inside)
  let η := OriginalSharpGP.sigma v ⊓ volume
  have left : η ≤ OriginalSharpGP.sigma v := inf_le_left
  have right : η ≤ volume := inf_le_right
  have bound : OriginalSharpGP.sigma v Uᶜ ≤ δ := by
    rw [OriginalSharpGP.sigma,Measure.map_apply (continuous_project v).measurable op.measurableSet.compl]
    exact (measure_mono pre).trans loss.le
  unfold shared
  rw [← measure_add_measure_compl op.measurableSet]
  exact add_le_add ((right U).trans small.le) ((left Uᶜ).trans bound)

theorem frequent_of_nonsingular :
    ∀ᵐ θ : ℝ, Circle.exp θ ∉ singular → frequent (Circle.exp θ) := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have back : ∀ᵐ θ : ℝ, ∀ m, Circle.exp θ ∉ near (δ m) →
      ∃ᶠ n in atTop, Circle.exp θ * spin n ∉ near (δ m) := by
    exact ae_all_iff.mpr fun m =>
      returns (near (δ m))ᶜ (near_open (δ m)).isClosed_compl
  filter_upwards [back] with θ h hs
  have small : Tendsto (fun m => δ m + δ m) atTop (𝓝 0) := by simpa using lim.add lim
  obtain ⟨m,hm⟩ := (small.eventually (gt_mem_nhds (shared_pos hs))).exists
  exact ⟨δ m,(pos m).1,h m (fun bad => hm.not_ge (shared_bound bad))⟩

end ConditionalPowers.GPRotationRecurrence
