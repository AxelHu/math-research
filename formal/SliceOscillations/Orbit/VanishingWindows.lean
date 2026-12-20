import SliceOscillations.Orbit.GrowingWindows

/-! Every finite vector of lengths vanishes continuously at a common
dense set of angles. A bump at the zero vector has positive angular mean near any direction. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.VanishingWindows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution WindowLaw

local instance circleMeas : MeasurableSpace Circle := borel Circle
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

variable {d : ℕ}

def tuple (l : Fin d → ℕ) (x : Torus) :=
  (e x,fun j => Angles.phase (x+l j • Rotation.shift))

def bump (u : Circle) (ε : ℝ) (z : Circle × (Fin d → ℝ)) :=
  max 0 (1 - dist z (u,0)/ε)

theorem continuous (u : Circle) (ε : ℝ) : Continuous (bump (d := d) u ε) :=
  continuous_const.max (continuous_const.sub
    ((continuous_id.dist continuous_const).div_const _))

theorem nonneg (u : Circle) (ε : ℝ) (z : Circle × (Fin d → ℝ)) :
    0 ≤ bump u ε z := le_max_left _ _

theorem bounded (u : Circle) {ε : ℝ} (p : 0 < ε) (z : Circle × (Fin d → ℝ)) :
    bump u ε z ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg p.le))

theorem approaches (l : Fin d → ℕ) :
    ∀ᶠ x : Torus in residual Torus, Tendsto (tuple l) (𝓝 x) (𝓝 (e x,0)) := by
  have t : ∀ᶠ x : Torus in residual Torus, ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Tendsto (fun y => Angles.phase (y+l j • Rotation.shift)) (𝓝 x) (𝓝 0) :=
    (eventually_all_finset _).mpr fun j _ => Spectrum.Residual.shift Spectrum.Residual.zero _
  filter_upwards [t] with x h
  exact e.continuous.continuousAt.tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => h j (Finset.mem_univ j))

theorem positive (l : Fin d → ℕ) (u : Circle) {ε : ℝ} (p : 0 < ε) :
    0 < WindowLaw.joint l (bump u ε) := by
  let f := fun x => bump u ε (tuple l x)
  have eq : WindowLaw.joint l (bump u ε) = ErgodicMean.mean volume f := by
    unfold WindowLaw.joint f
    simp only [tuple,Angles.phase,Rotation.step]
  have m : Measurable (tuple l) :=
    e.continuous.measurable.prodMk (measurable_pi_lambda _ fun _ =>
      Angles.phase_meas.comp (measurable_id.add measurable_const))
  have int : Integrable f volume :=
    Integrable.of_bound ((continuous u ε).measurable.comp m).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (nonneg u ε (tuple l x))]
        exact bounded _ p _)
  have a := dense_of_mem_residual (approaches l)
  obtain ⟨x,t,r⟩ := a.exists_mem_open (isOpen_ball.preimage e.continuous)
    ⟨e.symm u,show e (e.symm u) ∈ ball u ε by rw [e.apply_symm_apply]; exact mem_ball_self p⟩
  have h : Tendsto (tuple l) (𝓝 x) (𝓝 (e x,0)) := t
  have b : dist (e x,(0:Fin d → ℝ)) (u,0) < ε := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact r
  have q : Function.support f ∈ 𝓝 x := by
    filter_upwards [h (isOpen_ball.mem_nhds (mem_ball.mpr b))] with y hy
    have c : dist (tuple l y) (u,0) / ε < 1 := (div_lt_one p).mpr hy
    exact (lt_max_of_lt_right (sub_pos.mpr c)).ne'
  rw [eq,ErgodicMean.mean]
  exact div_pos ((integral_pos_iff_support_of_nonneg (fun _ => nonneg _ _ _) int).mpr
    (Measure.measure_pos_of_mem_nhds volume q)) measureReal_univ_pos

end SliceOscillations.Orbit.VanishingWindows
