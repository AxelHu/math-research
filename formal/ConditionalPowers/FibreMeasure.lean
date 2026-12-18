import ConditionalPowers.Coarea
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Passage from exact-dimensional conditional laws to a Lebesgue
essential *lower* bound on fibre dimensions. This applies once the
projection measure and its conditionals have been constructed and verified.
The mass distribution proof follows the similarly named lemmas in
DiagonalDimension (Entropy and tensors). -/

noncomputable section
open MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal NNReal

namespace ConditionalPowers.FibreMeasure
open Coarea

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]

def localSlope (z : X) (r : ℝ) : ℝ := Real.log (ν.real (ball z r)) / Real.log r

omit [IsFiniteMeasure ν] in
def exactLocal (d : ℝ) : Prop :=
    ∀ᵐ z ∂ν, Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 d)

omit [BorelSpace X] in
private lemma cell_cost (s : Set X) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (h : ∀ r, 0 < r → r < δ → ∀ x ∈ s, ν.real (ball x r) ≤ r^d)
    (T : Set X) (hT : ediam T ≤ ENNReal.ofReal (δ/2)) :
    ν (s ∩ T) ≤ ediam T ^ d := by
  rcases (s ∩ T).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  let b := (ediam T).toReal
  have hp : 0 ≤ b := ENNReal.toReal_nonneg
  have h₁ : b < δ := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    exact ht.trans_lt (by linarith)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
  have h₂ : ν.real (s ∩ T) ≤ b ^ d := by
    have he : Tendsto id (𝓝[>] b) (𝓝 b) := tendsto_id.mono_right nhdsWithin_le_nhds
    refine ge_of_tendsto (he.rpow_const (.inr hd)) ?_
    have hb : ∀ᶠ r in 𝓝[>] b, b < r := self_mem_nhdsWithin
    filter_upwards [hb, he.eventually_lt_const h₁] with r hr hu
    refine le_trans (measureReal_mono ?_) (h r (hp.trans_lt hr) hu x hx.1)
    intro y hy
    apply mem_ball.mpr
    refine lt_of_le_of_lt ((ENNReal.ofReal_le_iff_le_toReal hf).mp ?_) hr
    rw [←edist_dist]
    exact ediam_le_iff.mp le_rfl y hy.2 x hx.2
  have h₃ := ENNReal.ofReal_le_ofReal h₂
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ←ENNReal.ofReal_rpow_of_nonneg hp hd,show ENNReal.ofReal b = ediam T from
      ENNReal.ofReal_toReal hf] at h₃
  exact h₃

private lemma light_dimension (s : Set X) {d : ℝ≥0} (hs : ν s ≠ 0)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ s, ν.real (ball x r) ≤ r^(d:ℝ)) :
    (d:ℝ≥0∞) ≤ dimH s := by
  obtain ⟨δ,hδ,h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  apply le_dimH_of_hausdorffMeasure_ne_zero
  refine ne_of_gt ((pos_iff_ne_zero.mpr hs).trans_le ?_)
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup_of_le (ENNReal.ofReal (δ/2))
    (le_iSup_of_le (ENNReal.ofReal_pos.mpr (half_pos hδ)) ?_)
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hδt => ?_
  have hu : s ⊆ ⋃ n, s ∩ t n := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (ht hx)
    exact mem_iUnion.mpr ⟨n,hx,hn⟩
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  rcases (t n).eq_empty_or_nonempty with he|he
  · simp [he]
  exact le_iSup_of_le he
    (cell_cost ν s hδ d.2 (fun _ hr hu => h ⟨hr,hu⟩) (t n) (hδt n))

/-- Every positive-mass set of a finite exact-dimensional measure has
Hausdorff dimension at least its local dimension. -/
theorem mass_lower [SecondCountableTopology X] {d : ℝ} (h : exactLocal ν d)
    {s : Set X} (hs : ν s ≠ 0) : ENNReal.ofReal d ≤ dimH s := by
  by_contra! he
  obtain ⟨q,he,hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hr : (q:ℝ) < d := lt_of_not_ge fun h => hq.not_ge (by
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal h)
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r ∧ r<1 :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
      ((gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds)
  let U (n : ℕ) := {z : X | ∀ r : ℝ, 0<r → r<1/((n:ℝ)+1) → ν.real (ball z r) ≤ r^(q:ℝ)}
  have hAE : ∀ᵐ z ∂ν, z ∈ ⋃ n,U n := by
    filter_upwards [h,Measure.support_mem_ae (μ:=ν)] with z hz hsu
    have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ν.real (ball z r) ≤ r^(q:ℝ) := by
      filter_upwards [small,hz.eventually_const_lt hr] with r h₀ h₁
      have hpos : 0 < ν.real (ball z r) :=
        ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hsu _ (ball_mem_nhds _ h₀.1)).ne'
          (measure_ne_top _ _)
      rw [localSlope, lt_div_iff_of_neg (Real.log_neg h₀.1 h₀.2)] at h₁
      rw [←Real.log_le_log_iff hpos (Real.rpow_pos_of_pos h₀.1 _),Real.log_rpow h₀.1]
      exact h₁.le
    obtain ⟨δ,hδ,hH⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0<δ from hδ)
    exact mem_iUnion.mpr ⟨n,fun r hr₀ hr₁ => hH ⟨hr₀,hr₁.trans hn⟩⟩
  have hc : ν s ≤ ν (⋃ n, s∩U n) := by
    apply measure_mono_ae
    filter_upwards [hAE] with x hx hxs
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,hxs,hn⟩
  obtain ⟨n,hn⟩ : ∃ n, ν (s∩U n)≠0 := by
    by_contra! hz
    exact hs (nonpos_iff_eq_zero.mp (hc.trans_eq (measure_iUnion_null hz)))
  apply he.not_ge
  refine (light_dimension ν (s∩U n) hn ?_).trans (dimH_mono inter_subset_left)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1/((n:ℝ)+1),show (0:ℝ)<1/((n:ℝ)+1) by positivity,
    fun _ hr x hx => hx.2 _ hr.1 hr.2⟩

/-- A nonzero absolutely continuous observation law with exact-dimensional
conditional measures of mass on the fibres proves the corresponding
Lebesgue essential lower bound. No assertion about the construction of
the conditional laws is hidden in this lemma. -/
theorem essSup_lower [SecondCountableTopology X] {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {η : Measure (Fin k → ℝ)} (hη : η≠0) (ha : η ≪ volume) (ρ : (Fin k → ℝ) → Measure X)
    [∀ y, IsFiniteMeasure (ρ y)] {d : ℝ}
    (hρ : ∀ᵐ y ∂η, ρ y (fibre s f y)≠0 ∧ exactLocal (ρ y) d) :
    ENNReal.ofReal d ≤ essSup (fun y => dimH (fibre s f y)) (volume : Measure (Fin k → ℝ)) := by
  have h : (fun _ => ENNReal.ofReal d) ≤ᵐ[η] fun y => dimH (fibre s f y) := by
    filter_upwards [hρ] with y hy
    exact mass_lower (ρ y) hy.2 hy.1
  calc
    _ = essSup (fun _ => ENNReal.ofReal d) η := (essSup_const _ hη).symm
    _ ≤ essSup (fun y => dimH (fibre s f y)) η := essSup_mono_ae h
    _ ≤ _ := essSup_mono_measure ha

/-- The final measure-to-set fibre argument with countably many
approximants. The equality uses the actual Lebesgue essential supremum;
the only conditional hypotheses are the stated AC and local dimensions. -/
theorem essSup_eq_of_approximants [SecondCountableTopology X] {k : ℕ} {s : Set X}
    {f : X → Fin k → ℝ} (hf : LocallyLipschitzOn s f)
    (η : ℕ → Measure (Fin k → ℝ)) (hη : ∀ n, η n≠0) (ha : ∀ n, η n ≪ volume)
    (ρ : ℕ → (Fin k → ℝ) → Measure X) [∀ n y, IsFiniteMeasure (ρ n y)]
    (d : ℕ → ℝ) (hρ : ∀ n, ∀ᵐ y ∂η n, ρ n y (fibre s f y)≠0 ∧ exactLocal (ρ n y) (d n))
    (hd : dimH s-k ≤ ⨆ n, ENNReal.ofReal (d n)) :
    essSup (fun y => dimH (fibre s f y)) (volume : Measure (Fin k → ℝ)) = dimH s-k := by
  refine le_antisymm (essSup_fibre_locally hf) (hd.trans (iSup_le ?_))
  intro n
  exact essSup_lower (hη n) (ha n) (ρ n) (hρ n)

end ConditionalPowers.FibreMeasure
