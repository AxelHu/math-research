import PeakFlat.L1BandComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Passing from a central frequency Taylor comparison and an exponential
annulus estimate to uniform L¹ approximation of actual symbols. -/
noncomputable section
namespace PeakFlat.UniformGaussianL1
open MeasureTheory Measure Filter Topology Metric Set Module
open L1BandComparison
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_tails_tendsto_zero (H : V→ℝ) (hH : Integrable H) (hPos : ∀ x,0≤H x) :
    Tendsto (fun n : ℕ=>∫ x in (closedBall (0:V) (n:ℝ))ᶜ,H x) atTop (𝓝 0) := by
  let F (n : ℕ) := (closedBall (0:V) (n:ℝ))ᶜ.indicator H
  have hM (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (hH.indicator measurableSet_closedBall.compl).aestronglyMeasurable
  have hB (n : ℕ) : ∀ᵐ x ∂(volume : Measure V),‖F n x‖≤H x := by
    apply ae_of_all
    intro x
    by_cases hx : x∈(closedBall (0:V) (n:ℝ))ᶜ
    · simp [F,Set.indicator_of_mem hx,Real.norm_of_nonneg (hPos x)]
    · simp [F,Set.indicator_of_notMem hx,hPos x]
  have hT : ∀ᵐ x ∂(volume : Measure V),Tendsto (fun n=>F n x) atTop (𝓝 ((0:V→ℝ) x)) := by
    apply ae_of_all
    intro x
    have ev : (fun n=>F n x) =ᶠ[atTop] (fun _=>0) := by
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
      have h : ‖x‖≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hx : x∈closedBall (0:V) (n:ℝ) := mem_closedBall_zero_iff.mpr h
      exact Set.indicator_of_notMem (notMem_compl_iff.mpr hx) H
    exact tendsto_const_nhds.congr' ev.symm
  have h := tendsto_integral_of_dominated_convergence H hM hH hB hT
  simpa only [F,integral_indicator measurableSet_closedBall.compl,Pi.zero_apply,integral_zero] using h

/-- Uniform in the array as long as the compact-core error is uniform and
the outer-annulus exponential error defeats the annulus volume. -/
theorem uniform_L1_of_core_and_annulus {A : ℕ→Type*}
    (F G : ∀ n,A n→V→ℂ) (H : V→ℝ)
    (hf : ∀ n a,Integrable (F n a)) (hg : ∀ n a,Integrable (G n a))
    (hH : Integrable H) (hPos : ∀ x,0≤H x)
    (s R η : ℕ→ℝ) (hη : ∀ n,0≤η n)
    (hCore : ∀ r ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ a x,‖x‖≤r → ‖F n a x-G n a x‖≤ε)
    (hgH : ∀ n a x,‖G n a x‖≤H x)
    (hTail : ∀ n a x,‖x‖≤s n → ‖F n a x‖≤H x)
    (hAnn : ∀ n a x,s n<‖x‖ → ‖x‖≤R n → ‖F n a x‖≤η n)
    (hOutside : ∀ n a x,R n<‖x‖ → F n a x=0)
    (hVolume : Tendsto (fun n=>(volume : Measure V).real (closedBall (0:V) (R n))*η n) atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ a,(∫ x,‖F n a x-G n a x‖)≤ε := by
  intro ε he
  have hThird : 0<ε/3 := by positivity
  obtain ⟨r,hrTail⟩ := ((integrable_tails_tendsto_zero H hH hPos).eventually_lt_const
    (show 0<ε/6 by positivity)).exists
  let v := (volume : Measure V).real (closedBall (0:V) (r:ℝ))
  let δ := ε/(3*(1+v))
  have hv : 0≤v := measureReal_nonneg
  have hδ : 0<δ := by positivity
  have hCoreSmall : v*δ≤ε/3 := by
    dsimp only [δ]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<3*(1+v))]
    nlinarith only [he,hv]
  filter_upwards [hCore r δ hδ,hVolume.eventually_lt_const hThird] with n hN hVol a
  have hBound := L1_error_core_tail_annulus (F n a) (G n a) H (hf n a) (hg n a) hH (hη n) hPos
    (hN a) (hgH n a) (fun x _ hx=>hTail n a x hx) (hAnn n a) (hOutside n a)
  exact hBound.trans (by
    change v*δ+2*(∫ x in (closedBall (0:V) (r:ℝ))ᶜ,H x)+
      (volume : Measure V).real (closedBall (0:V) (R n))*η n≤ε
    linarith only [hCoreSmall,hrTail,hVol])

#print axioms uniform_L1_of_core_and_annulus
end PeakFlat.UniformGaussianL1
