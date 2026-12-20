import SliceOscillations.Transfer.Positive

/-! Weak estimate relative to a finite observation window. The threshold
is transported with the error, so no invariant density is needed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Hopf

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Forward Averages.Envelope Averages.Maximal Positive

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} {S : Family X} {g : X → ℝ} {U : Set X}

def ind (U : Set X) := U.indicator (fun _ => (1:ℝ))

theorem marked (m : MeasurableSet U) : Measurable (ind U) :=
  measurable_const.indicator m

theorem integrable_ind (m : MeasurableSet U) (i : μ U ≠ ∞) : Integrable (ind U) μ :=
  (integrableOn_const i).integrable_indicator m

theorem cost (m : MeasurableSet U) : (∫ x, ind U x ∂μ) = μ.real U :=
  integral_indicator_one m

theorem weak_finite (s : Conservative μ S) (m : MeasurableSet U) (i : μ U ≠ ∞)
    (mg : Measurable g) (ig : Integrable g μ) (nn : 0 ≤ g)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    μ (U ∩ event (track S (g - t • ind U)) 0 N) ≤ ENNReal.ofReal ((∫ x, g x ∂μ)/t) := by
  let E := event (track S (g - t • ind U)) 0 N
  have f : μ (U ∩ E) ≠ ∞ := ne_top_of_le_ne_top i (measure_mono inter_subset_left)
  have b := integrable_ind m i
  have a := hopf s (g := g - t • ind U) (mg.sub ((show Measurable (fun _ : X => t) from measurable_const).smul (marked m))) (ig.sub (b.smul t)) N
  change 0 ≤ ∫ x in E, g x - t * ind U x ∂μ at a
  rw [integral_sub ig.integrableOn ((b.const_mul t).integrableOn),integral_const_mul,cost m,
    measureReal_restrict_apply m] at a
  rw [← ofReal_measureReal f]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ ht,mul_comm]
  exact (sub_nonneg.mp a).trans (setIntegral_le_integral ig (ae_of_all _ nn))

omit [MeasurableSpace X] in
theorem zero_cover (r : ℕ → X → ℝ) : exceeds r 0 ⊆ ⋃ n, event r 0 n := by
  rintro x ⟨n,h⟩
  have p : 0 < ∑ i ∈ Finset.range n, r i x :=
    pos_of_mul_pos_right h (by positivity : 0 ≤ (n:ℝ)⁻¹)
  refine mem_iUnion.mpr ⟨n,lt_of_lt_of_le ?_ (contains (r := r) (t := 0) le_rfl x)⟩
  simpa [partialSum] using p

theorem weak (s : Conservative μ S) (m : MeasurableSet U) (i : μ U ≠ ∞)
    (mg : Measurable g) (ig : Integrable g μ) (nn : 0 ≤ g)
    {t : ℝ} (ht : 0 < t) :
    μ (U ∩ exceeds (track S (g - t • ind U)) 0) ≤ ENNReal.ofReal ((∫ x, g x ∂μ)/t) := by
  let r := track S (g - t • ind U)
  have inc : Monotone (fun n => U ∩ event r 0 n) :=
    fun _ _ h => inter_subset_inter_right U (Averages.Envelope.monotone r 0 h)
  refine (measure_mono (inter_subset_inter_right U (zero_cover r))).trans ?_
  rw [inter_iUnion,inc.measure_iUnion]
  exact iSup_le (weak_finite s m i mg ig nn ht)

end SliceOscillations.Transfer.Hopf
