import SliceOscillations.Spectrum.Atoms

/-! The centered spectrum is atomic, its support is perfect, and
the sum of the square roots of its atom masses diverges on every
open set meeting the support. Zero belongs to the support despite
having zero mass. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.PerfectSupport

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Residual Atoms

def root (j : ℤ) := Real.sqrt (spectrum.real {freq j})

def amplitudes (U : Set Torus) := {j : ℤ | freq j ∈ U}.indicator root

theorem formula (j : ℤ) : root j = ‖Centered.mode j‖ := by
  rw [root,measureReal_def,Atoms.singleton,Centered.mass,
    ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem at_mode {j : ℤ} (p : fourierCoeff width j ≠ 0)
    {U : Set Torus} (u : U ∈ 𝓝 (freq j)) : ¬ Summable (amplitudes U) := by
  intro h
  apply Localization.one signal p Rotation.shift u
  apply h.congr_cofinite
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with i hi
  change {j : ℤ | freq j ∈ U}.indicator root i =
    {j : ℤ | freq j ∈ U}.indicator (fun k => ‖fourierCoeff width k‖) i
  by_cases m : i ∈ {j : ℤ | freq j ∈ U}
  · rw [indicator_of_mem m,indicator_of_mem m,formula,Centered.off_zero hi]
  rw [indicator_of_notMem m,indicator_of_notMem m]

theorem nonzero {U : Set Torus} {j : ℤ} (h : amplitudes U j ≠ 0) :
    freq j ∈ U ∧ Centered.mode j ≠ 0 := by
  by_cases m : j ∈ {k : ℤ | freq k ∈ U}
  · rw [amplitudes,indicator_of_mem m,formula] at h
    exact ⟨m,norm_ne_zero_iff.mp h⟩
  exact False.elim (h (indicator_of_notMem m _))

theorem zero : 0 ∈ spectrum.support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U u => ?_
  have a : U ∈ 𝓝 (freq 0) := by simpa only [freq,zero_smul] using u
  by_contra h
  apply at_mode Arithmetic.nonzero a
  have eq : amplitudes U = 0 := by
    funext i
    by_contra bad
    exact h (Atoms.positive.mpr ⟨i,nonzero bad⟩)
  rw [eq]
  exact summable_zero

theorem local_divergence {x : Torus} (p : x ∈ spectrum.support)
    {U : Set Torus} (u : U ∈ 𝓝 x) : ¬ Summable (amplitudes U) := by
  obtain ⟨V,v,op,m⟩ := _root_.mem_nhds_iff.mp u
  obtain ⟨j,h,n⟩ := Atoms.positive.mp ((Measure.mem_support_iff_forall _).mp p V (op.mem_nhds m))
  have nz : j ≠ 0 := fun e => n (e ▸ Centered.zero)
  rw [Centered.off_zero nz] at n
  exact at_mode n (mem_of_superset (op.mem_nhds h) v)

theorem perfect : Perfect spectrum.support := by
  refine ⟨Measure.isClosed_support,preperfect_iff_nhds.mpr ?_⟩
  intro x p U u
  by_contra h
  apply local_divergence p u
  apply summable_of_hasFiniteSupport
  have b : (freq ⁻¹' {x}).Finite := (finite_singleton x).preimage Atoms.injective.injOn
  apply b.subset
  intro i hi
  obtain ⟨v,n⟩ := nonzero (U := U) (j := i) hi
  change freq i = x
  exact Classical.byContradiction fun ne => h ⟨freq i,⟨v,supported n⟩,ne⟩

end SliceOscillations.Spectrum.PerfectSupport
