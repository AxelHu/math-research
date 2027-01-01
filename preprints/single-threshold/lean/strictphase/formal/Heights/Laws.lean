import Heights.Potential
import Heights.Transfer

/-! # Finite laws, order and uniqueness on contracting traps -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Laws

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}

/-- Killed transfer on projected measures. This description has no
address-space regularity assumptions and no prescribed densities. -/
structure Family (P : Chain S I) (H M : S → ℝ) (D L : ℝ) (A : S → I → X → X)
    (K : Set X) (B : S → Measure X) : Prop where
  finite : ∀ s, IsFiniteMeasure (B s)
  mass : ∀ s, (B s).real univ = V P H M D L s
  stays : ∀ s, ∀ᵐ x ∂B s, x ∈ K
  push : ∀ s, 0 < lift H L s → ∀ E, MeasurableSet E →
    (B s).real E = ∑ i, P.p s i * (B (P.move s i)).real (A s i ⁻¹' E)

omit [BorelSpace X] [MetricSpace X] in
lemma null (R : Family P H M D L A K B) (w : Walk P H M D J)
    (hs : lift H L s ≤ 0) : B s = 0 := by
  haveI := R.finite s
  exact Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp ((R.mass s).trans (dead w hs)))

def resize (ν : ProbabilityMeasure K) (r : ℝ) : Measure X :=
  ENNReal.ofReal r • (ν : Measure K).map ((↑) : K → X)

instance (ν : ProbabilityMeasure K) (r : ℝ) : IsFiniteMeasure (resize ν r) := by
  constructor
  rw [resize,Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_subtype_coe
    MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

omit [MetricSpace X] [BorelSpace X] in
lemma resized (ν : ProbabilityMeasure K) {r : ℝ} (hr : 0 ≤ r)
    {F : Set X} (hf : MeasurableSet F) :
    (resize ν r).real F = r * (ν : Measure K).real (((↑) : K → X) ⁻¹' F) := by
  rw [resize,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr,Measure.map_apply measurable_subtype_coe hf]
  rfl

lemma supported (hk : IsCompact K) (ν : ProbabilityMeasure K) (r : ℝ) :
    ∀ᵐ x ∂resize ν r, x ∈ K := by
  rw [ae_iff]
  change resize ν r Kᶜ = 0
  rw [resize,Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_subtype_coe
    hk.measurableSet.compl,show ((↑) : K → X) ⁻¹' Kᶜ = ∅ from
      eq_empty_of_forall_notMem (fun x hx ↦ hx x.property),measure_empty,mul_zero]

theorem construct (w : Walk P H M D J) (ha : ∀ s i, Continuous (A s i))
    (hk : IsCompact K) (hn : K.Nonempty) (ht : ∀ s i, MapsTo (A s i) K K)
    (L : ℝ) :
    ∃ B, Family P H M D L A K B := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let C (s : S) (i : I) : C(K,K) :=
    ⟨fun x ↦ ⟨A s i x,ht s i x.property⟩,
      ((ha s i).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ν,hν⟩ := consistent (change w L) C ⟨x,hx⟩
  refine ⟨fun s ↦ resize (ν s) (V P H M D L s),
    fun s ↦ inferInstance,?_,fun s ↦ supported hk _ _,?_⟩
  · intro s
    rw [resized _ (positive w L s) MeasurableSet.univ,preimage_univ,probReal_univ,mul_one]
  intro s hs F hf
  rw [resized _ (positive w L s) hf,← hν s,
    transfer_event _ _ _ _ (measurable_subtype_coe hf),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [resized _ (positive w _ _) ((ha s i).measurable hf),← mul_assoc,
    ← mul_assoc,← pay w hs]
  rfl

end Laws

section Trap

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}

structure Trap (A : S → I → X → X) (K : Set X) (ρ : ℝ) : Prop where
  compact : IsCompact K
  inhabited : K.Nonempty
  cont : ∀ s i, Continuous (A s i)
  maps : ∀ s i, MapsTo (A s i) K K
  rate : 0 ≤ ρ
  decay : ρ < 1
  short : ∀ s i, ∀ x ∈ K, ∀ y ∈ K, dist (A s i x) (A s i y) ≤ ρ * dist x y

omit [MetricSpace X] [BorelSpace X] in
lemma misses (R : Family P H M D L A K B) (s : S)
    (he : ∀ x ∈ K, x ∉ E) : (B s).real E = 0 := by
  haveI := R.finite s
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    (measure_eq_zero_iff_ae_notMem.mpr ((R.stays s).mono he))

omit [MetricSpace X] [BorelSpace X] in
lemma carries (R : Family P H M D L A K B) (s : S)
    (he : K ⊆ E) : (B s).real E = V P H M D L s := by
  refine (measureReal_congr ?_).trans (R.mass s)
  filter_upwards [R.stays s] with x hx
  exact propext (iff_of_true (he hx) (mem_univ x))

variable (T : Trap A K ρ) (w : Walk P H M D J)
    (R : Family P H M D L A K B) (Y : Family P H M D U A K W)

include T w R Y

lemma compare_sets (h : L ≤ U) (s : S) (n : ℕ)
    (he : MeasurableSet E) (hf : MeasurableSet F)
    (hEF : ∀ x ∈ K, x ∈ E → ∀ y ∈ K, dist x y ≤ ρ^n * Metric.diam K → y ∈ F) :
    (B s).real E ≤ (W s).real F := by
  induction n generalizing s E F with
  | zero =>
    by_cases ho : ∃ x ∈ K, x ∈ E
    · obtain ⟨x,hx,hx'⟩ := ho
      have hall : K ⊆ F := fun y hy ↦ hEF x hx hx' y hy (by
        rw [pow_zero,one_mul]
        exact Metric.dist_le_diam_of_mem T.compact.isBounded hx hy)
      haveI := R.finite s
      rw [carries Y s hall]
      exact (measureReal_mono (subset_univ E)).trans ((R.mass s).trans_le (monotone_mass w s h))
    push Not at ho
    rw [misses R s ho]
    exact measureReal_nonneg
  | succ n ih =>
    by_cases hl : 0 < lift H L s
    · have hu : 0 < lift H U s := hl.trans_le (add_le_add_right h _)
      rw [R.push s hl _ he,Y.push s hu _ hf]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (ih _ ((T.cont s i).measurable he) ((T.cont s i).measurable hf) ?_) (P.nonneg _ _)
      intro x hx hx' y hy hxy
      apply hEF _ (T.maps s i hx) hx' _ (T.maps s i hy)
      rw [pow_succ',mul_assoc]
      exact (T.short s i x hx y hy).trans (mul_le_mul_of_nonneg_left hxy T.rate)
    rw [null R w (le_of_not_gt hl)]
    simpa only [measureReal_def,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero] using
      (measureReal_nonneg (μ := W s) (s := F))

end Trap

section Order

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable (T : Trap A K ρ) (w : Walk P H M D J)
    (R : Family P H M D L A K B) (Y : Family P H M D U A K W)

include T w R Y

lemma closed_order (h : L ≤ U) (s : S) (he : IsClosed E) :
    B s E ≤ W s E := by
  haveI := R.finite s
  haveI := Y.finite s
  rw [E.measure_eq_iInf_isOpen (W s)]
  refine le_iInf fun F ↦ le_iInf fun hef ↦ le_iInf fun hf ↦ ?_
  obtain ⟨δ,hδ,hu⟩ := (T.compact.inter_right he).exists_cthickening_subset_open hf
    (inter_subset_right.trans hef)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one T.rate T.decay).mul_const (Metric.diam K)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  apply (ENNReal.toReal_le_toReal (measure_ne_top (B s) _) (measure_ne_top (W s) _)).mp
  apply compare_sets T w R Y h s n he.measurableSet hf.measurableSet
  intro x hx hx' y _ hxy
  exact hu (Metric.mem_cthickening_of_dist_le y x δ _ ⟨hx,hx'⟩
    (by rw [dist_comm]; exact hxy.trans hn.le))

theorem order (h : L ≤ U) (s : S) : B s ≤ W s := by
  haveI := R.finite s
  haveI := Y.finite s
  apply Measure.le_iff.mpr
  intro A ha
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,hs,hc,hb⟩ := ha.exists_isClosed_lt_add (measure_ne_top (B s) A)
    (ENNReal.ofReal_pos.mpr hε).ne'
  have hh := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hb.le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hh
  exact hh.trans (add_le_add_left (ENNReal.toReal_mono (measure_ne_top _ _)
    ((closed_order T w R Y h s hc).trans (measure_mono hs))) _)

omit Y in
theorem unique (Y' : Family P H M D L A K W) : B = W :=
  funext fun s ↦ le_antisymm (order T w R Y' le_rfl s) (order T w Y' R le_rfl s)

end Order

end Heights
end
