import SliceOscillations.Weyl.Clipping

/-! Every open set of integrals containing the stationary values eventually
contains all long-window averages, with a single cutoff for all starts. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Uniform

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Windows Averages.Maximal

variable {p : Space} {F : Space → ℝ} {μ : Measure Space}

theorem eventually_inside (k : IsCompact (orbit p)) (h : Continuous F)
    {U : Set ℝ} (o : IsOpen U)
    (a : ∀ μ : Measure Space, IsProbabilityMeasure μ → On (hull p.1 p.2) μ →
      (∫ q, F q ∂μ) ∈ U) :
    ∀ᶠ n in atTop, ∀ s, Windows.mean p F s n ∈ U := by
  by_contra z
  have many : ∀ j : ℕ, ∃ n ≥ j, ∃ s, Windows.mean p F s n ∉ U := by
    intro j
    obtain ⟨n,m,t⟩ := frequently_atTop.mp (not_eventually.mp z) j
    exact ⟨n,m,not_forall.mp t⟩
  choose n b s w using many
  obtain ⟨ν,i,m,l⟩ := Clipping.extract k s n (tendsto_atTop_mono b tendsto_id)
  exact (o.isClosed_compl.mem_of_tendsto (l F h) (Eventually.of_forall w)) (a ν i m)

theorem bound (k : IsCompact (orbit p)) (h : Continuous F) :
    ∃ B, ∀ i, |sequence p F i| ≤ B := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn h.continuousOn
  exact ⟨C,fun i => by rw [← Real.norm_eq_abs]; exact b _ (visit p i)⟩

variable [IsProbabilityMeasure μ]

theorem integrable (k : IsCompact (orbit p)) (m : On (hull p.1 p.2) μ) (h : Continuous F) :
    Integrable F μ := by
  obtain ⟨G,g⟩ := Clipping.extend k h
  exact (G.integrable μ).congr (Clipping.ae_eq m g)

theorem read (k : IsCompact (orbit p)) (m : On (hull p.1 p.2) μ) (h : Continuous F)
    {n : ℕ} (t : 0 < n) :
    (∫ q, Windows.obs n F q ∂μ) = ∫ q, F q ∂μ := by
  have i (j : ℕ) : Integrable (fun q => F (move j q)) μ :=
    (Stationary.step m.1 j).integrable_comp_of_integrable (integrable k m h)
  unfold Windows.obs avg Windows.sequence
  rw [integral_const_mul,integral_finset_sum _ (fun j _ => i j)]
  simp only [invariant m.1 _ h.measurable,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

end SliceOscillations.Weyl.Uniform
