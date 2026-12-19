import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

/-! Passing compactness of actual L¹ densities to uniform visibility.
This is the final functional-analytic implication from the radial laws;
it does not construct those laws from self-similarity. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace ObservedBands.Visibility

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem setIntegral_sub_le_dist (f g : Ω →₁[μ] ℝ) (S : Set Ω) :
    |(∫ x in S, f x ∂μ)-(∫ x in S, g x ∂μ)| ≤ dist f g := by
  rw [←Real.norm_eq_abs,←integral_sub (L1.integrable_coeFn f).integrableOn
    (L1.integrable_coeFn g).integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]
  exact setIntegral_le_integral ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).norm
    (Eventually.of_forall fun _ => norm_nonneg _)

/-- A compact family of actual L¹ densities, signed or unsigned,
has uniformly absolutely continuous set integrals. -/
theorem compact_uniform_setIntegral {K : Set (Ω →₁[μ] ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ f ∈ K, ∀ S : Set Ω, μ S<δ → |∫ x in S, f x ∂μ|<ε := by
  let L := Filter.comap (μ : Set Ω→ℝ≥0∞) (𝓝 0)
  have ht : Tendsto (μ : Set Ω→ℝ≥0∞) L (𝓝 0) := tendsto_comap
  obtain ⟨J,hJ,hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (by positivity)
  have q : ∀ᶠ S in L, ∀ g∈J, |∫ x in S, g x ∂μ|<ε/2 := (hJ.eventually_all).mpr (by
    intro g _
    have r := (L1.integrable_coeFn g).tendsto_setIntegral_nhds_zero ht
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp r (ε/2) (by positivity)))
  obtain ⟨δ,hδ,hsmall⟩ := ((ENNReal.nhds_zero_basis.comap
    (μ : Set Ω→ℝ≥0∞)).eventually_iff).mp q
  refine ⟨δ,hδ,?_⟩
  intro f hf S hs
  have hf' := hcover hf
  obtain ⟨g,hg,hball⟩ := mem_iUnion₂.mp hf'
  have z : |∫ x in S, g x ∂μ|<ε/2 := hsmall hs g hg
  have u := setIntegral_sub_le_dist f g S
  have v : dist f g<ε/2 := hball
  have abs := abs_add_le ((∫ x in S, f x ∂μ)-(∫ x in S, g x ∂μ)) (∫ x in S, g x ∂μ)
  rw [sub_add_cancel] at abs
  linarith

/-- A continuously parametrized compact family cannot put a fixed positive
mass on sets whose reference measure tends to zero. The sets may vary
arbitrarily with the parameter, as for visible direction sets. -/
theorem uniform_support_area {P : Type*} [TopologicalSpace P] {C : Set P} (hC : IsCompact C)
    (f : P→Ω →₁[μ] ℝ) (hf : ContinuousOn f C)
    (S : P→Set Ω) {c : ℝ} (hc : 0<c)
    (hmass : ∀ p∈C, c≤∫ x in S p, f p x ∂μ) :
    ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ p∈C, δ≤μ (S p) := by
  obtain ⟨δ,hd,hsmall⟩ := compact_uniform_setIntegral (hC.image_of_continuousOn hf) hc
  refine ⟨δ,hd,fun p hp => le_of_not_gt fun ht => ?_⟩
  have h := hsmall (f p) (mem_image_of_mem f hp) (S p) ht
  exact h.not_ge ((hmass p hp).trans (le_abs_self _))


section Directions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The direction is defined as zero at the pin; that atom is removed
from the direction set and from the source law. -/
def direction (p x : E) : E := ‖x-p‖⁻¹ • (x-p)

theorem direction_measurable (p : E) : Measurable (direction p) := by
  unfold direction
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem direction_continuousOn (p : E) : ContinuousOn (direction p) ({p}ᶜ : Set E) := by
  have C : Continuous (fun x:E => x-p) := continuous_id.sub continuous_const
  have b : ∀ x ∈ ({p}ᶜ : Set E), ‖x-p‖≠0 := by
    intro x hx
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  exact (C.norm.continuousOn.inv₀ b).smul C.continuousOn

omit [SecondCountableTopology E] in
/-- Visibility images of compact sets are Borel even though the pin
is deleted before applying the noncontinuous global observation. -/
theorem direction_image_measurable {A : Set E} (hA : IsCompact A) (p : E) :
    MeasurableSet (direction p '' (A \ {p})) := by
  let K (n : ℕ) := A∩{x : E | 1/(n+1:ℝ) ≤ ‖x-p‖}
  have sub (n : ℕ) : K n⊆({p}ᶜ : Set E) := by
    intro x hx
    change x≠p
    intro e
    have hn := hx.2
    change 1/(n+1:ℝ)≤‖x-p‖ at hn
    rw [e,sub_self,norm_zero] at hn
    exact (not_le_of_gt (by positivity : (0:ℝ)<1/(n+1:ℝ))) hn
  have kc (n : ℕ) : IsCompact (K n) := hA.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have union : A \ {p}=⋃ n,K n := by
    ext x
    constructor
    · intro hx
      have ne : x≠p := hx.2
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
      exact mem_iUnion.mpr ⟨n,hx.1,hn.le⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨hn.1,sub n hn⟩
  rw [union,image_iUnion]
  exact MeasurableSet.iUnion fun n =>
    ((kc n).image_of_continuousOn ((direction_continuousOn p).mono (sub n))).measurableSet

/-- Give the uniform visible-area conclusion for the actual radial
direction map and a probability carried by a compact source. The
reference measure may, in particular, be surface measure carried by
the sphere. The L¹ continuity and the density formula are inputs. -/
theorem uniform_radial_area (A C : Set E) (hA : IsCompact A) (hC : IsCompact C)
    (ν σ : Measure E) [IsProbabilityMeasure ν]
    (supported : ∀ᵐ x ∂ν, x∈A) (noPinAtoms : ∀ p∈C, ν {p}=0)
    (f : E→E →₁[σ] ℝ) (hf : ContinuousOn f C)
    (density : ∀ p∈C, ∀ T, MeasurableSet T →
      (ν.map (direction p)).real T = ∫ x in T, f p x ∂σ) :
    ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ p∈C, δ ≤ σ (direction p '' (A \ {p})) := by
  apply uniform_support_area hC f hf (fun p => direction p '' (A \ {p})) (c:=1) zero_lt_one
  intro p hp
  have hs := direction_image_measurable hA p
  have md := direction_measurable p
  have nap : ∀ᵐ x ∂ν, x∉({p}:Set E) := ae_iff.mpr (by simpa using noPinAtoms p hp)
  have a : ∀ᵐ x ∂ν, x∈direction p ⁻¹' (direction p '' (A \ {p})) := by
    filter_upwards [supported,nap] with x hx hy
    exact mem_image_of_mem _ ⟨hx,hy⟩
  rw [←density p hp _ hs,measureReal_def,Measure.map_apply md hs,
    (mem_ae_iff_prob_eq_one (hs.preimage md)).mp a,ENNReal.toReal_one]

end Directions

end ObservedBands.Visibility
