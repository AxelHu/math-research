import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! An integrated Hausdorff covering argument for the upper dimension of
ordinary level sets. It does not require the source set to be measurable.
The measurable counting functions use closures of images of individual
covering sets, not measurability of a parameterized Hausdorff measure. -/

noncomputable section
open MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal NNReal

namespace ConditionalPowers.Coarea

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def fibre {k : ℕ} (s : Set X) (f : X → Fin k → ℝ) (y : Fin k → ℝ) : Set X :=
    s ∩ f ⁻¹' {y}

private theorem small_cover (s : Set X) {d : ℝ} (hd : 0<d) (h : μH[d] s=0)
    {r c : ℝ≥0∞} (hr : 0<r) (hc : 0<c) :
    ∃ t : ℕ → Set X, s ⊆ ⋃ n,t n ∧ (∀ n, ediam (t n)≤r) ∧
      (∑' n, ediam (t n)^d)<c := by
  classical
  rw [hausdorffMeasure_apply] at h
  have hi : (⨅ (t : ℕ → Set X) (_ : s ⊆ iUnion t) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n)^d) ≤ 0 :=
    (le_iSup₂_of_le r hr le_rfl).trans_eq h
  have hi' := hi.trans_lt hc
  simp only [iInf_lt_iff] at hi'
  obtain ⟨t,ht,htr,hcost⟩ := hi'
  refine ⟨t,ht,htr,?_⟩
  convert hcost using 2
  ext n
  by_cases hn : (t n).Nonempty
  · simp [hn]
  · rw [not_nonempty_iff_eq_empty] at hn
    simp [hn,ENNReal.zero_rpow_of_pos hd]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma target_volume {k : ℕ} {f : X → Fin k → ℝ} {s a : Set X}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) (ha : a ⊆ s) :
    volume (closure (f '' a)) ≤ (L:ℝ≥0∞)^k * ediam a ^ k := by
  calc
    _ ≤ ediam (closure (f '' a)) ^ Fintype.card (Fin k) := Real.volume_pi_le_diam_pow _
    _ ≤ _ := by
      rw [ediam_closure,Fintype.card_fin,←mul_pow]
      apply pow_le_pow_left' _ k
      exact ediam_image_le_iff.mpr fun x hx y hy =>
        (hf (ha hx) (ha hy)).trans (mul_le_mul_right (edist_le_ediam_of_mem hx hy) _)

/-- The integrated-cover estimate: if s has zero (u+k)-dimensional
Hausdorff measure, its fibres have zero u-dimensional Hausdorff measure
for Lebesgue-a.e. output. -/
theorem hausdorff_fibre_null {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) {u : ℝ} (hu : 0<u) (hs : μH[u+k] s=0) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), μH[u] (fibre s f y)=0 := by
  classical
  let r (n : ℕ) : ℝ≥0∞ := (1/2)^n
  have hr (n : ℕ) : 0<r n := ENNReal.pow_pos (by norm_num) _
  choose c hc hrad hcost using fun n : ℕ => small_cover s (show 0<u+k by positivity) hs (hr n) (hr n)
  let A (n i : ℕ) := s ∩ c n i
  let V (n i : ℕ) := closure (f '' A n i)
  let F (n : ℕ) (y : Fin k → ℝ) :=
    ∑' i, (V n i).indicator (fun _ => ediam (A n i)^u) y
  have hV (n i : ℕ) : MeasurableSet (V n i) := isClosed_closure.measurableSet
  have hF (n : ℕ) : Measurable (F n) := Measurable.ennreal_tsum fun i =>
    measurable_const.indicator (hV n i)
  have hA (n i : ℕ) : A n i ⊆ s := inter_subset_left
  have hradA (n i : ℕ) : ediam (A n i) ≤ r n := (ediam_mono inter_subset_right).trans (hrad n i)
  have hbound (n : ℕ) : ∫⁻ y, F n y ≤ (L:ℝ≥0∞)^k*r n := by
    rw [show (∫⁻ y, F n y) = ∫⁻ y, ∑' i, (V n i).indicator (fun _ => ediam (A n i)^u) y by rfl,
      lintegral_tsum (fun i => (measurable_const.indicator (hV n i)).aemeasurable)]
    calc
      _ = ∑' i, ediam (A n i)^u * volume (V n i) := by
        congr 1; funext i
        exact lintegral_indicator_const (hV n i) _
      _ ≤ ∑' i, (L:ℝ≥0∞)^k * ediam (c n i)^(u+k) := by
        apply ENNReal.tsum_le_tsum
        intro i
        calc
          _ ≤ ediam (A n i)^u * ((L:ℝ≥0∞)^k * ediam (A n i)^k) :=
            mul_le_mul_right (target_volume hf (hA n i)) _
          _ = (L:ℝ≥0∞)^k * ediam (A n i)^(u+k) := by
            rw [ENNReal.rpow_add_of_nonneg u (k:ℝ) hu.le (by positivity), ENNReal.rpow_natCast]; ac_rfl
          _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow (ediam_mono inter_subset_right)
            (by positivity)) _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hcost n).le _
  have hsum : (∫⁻ y, ∑' n, F n y) < ∞ := by
    rw [lintegral_tsum (fun n => (hF n).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_
    rw [ENNReal.tsum_mul_left]
    have E : (∑' n : ℕ, r n) = 2 := by
      simp [r,ENNReal.tsum_geometric]
    rw [E]
    finiteness
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hF) hsum.ne] with y hy
  let U (n i : ℕ) : Set X := if y∈V n i then A n i else ∅
  have cover (n : ℕ) : fibre s f y ⊆ ⋃ i,U n i := by
    rintro x ⟨hsx,hxy⟩
    have e : f x=y := hxy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc n hsx)
    have hAi : x ∈ A n i := ⟨hsx,hi⟩
    have hVi : y∈V n i := subset_closure ⟨x,hAi,e⟩
    exact mem_iUnion.mpr ⟨i,by simpa [U,hVi] using hAi⟩
  have diam (n i : ℕ) : ediam (U n i) ≤ r n := by
    by_cases h : y∈V n i <;> simp [U,h,hradA]
  have cost (n : ℕ) : ∑' i, ediam (U n i)^u = F n y := by
    change (∑' i, _) = ∑' i, _
    congr 1; funext i
    by_cases h : y∈V n i
    · simp [U,h]
    · simp [U,h,ENNReal.zero_rpow_of_pos hu]
  have hrl : Tendsto r atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have cap := hausdorffMeasure_le_liminf_tsum u (fibre s f y) r hrl U
    (Eventually.of_forall diam) (Eventually.of_forall cover)
  simp_rw [cost] at cap
  rw [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne).liminf_eq] at cap
  exact nonpos_iff_eq_zero.mp cap


/-- Countably many positive epsilon bounds yield the real endpoint. -/
theorem dimH_fibre_bound {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) (u : ℝ≥0) (hs : dimH s ≤ (u:ℝ≥0∞)+k) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), dimH (fibre s f y) ≤ u := by
  let p (n : ℕ) : ℝ≥0 := u+(1/2)^n
  have hp (n : ℕ) : 0<(p n:ℝ) := by
    rw [show (p n:ℝ) = (u:ℝ)+(1/2)^n by
      simp [p,NNReal.coe_add,NNReal.coe_pow]]
    positivity
  have hpn (n : ℕ) : u < p n := by
    apply lt_add_of_pos_right
    exact pow_pos (by norm_num) _
  have hzero (n : ℕ) : μH[(p n:ℝ)+k] s=0 := by
    have ht : dimH s < ((p n+(k:ℝ≥0):ℝ≥0):ℝ≥0∞) := by
      push_cast
      apply hs.trans_lt
      exact ENNReal.add_lt_add_right (ENNReal.natCast_ne_top k) (ENNReal.coe_lt_coe.mpr (hpn n))
    simpa only [NNReal.coe_add,NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt ht
  have hAE := ae_all_iff.mpr fun n : ℕ => hausdorff_fibre_null hf (hp n) (hzero n)
  filter_upwards [hAE] with y hy
  have ht : Tendsto p atTop (𝓝 u) := by
    simpa only [p,add_zero] using tendsto_const_nhds.add
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1/2:ℝ≥0)<1 by norm_num))
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.continuous_coe.continuousAt.tendsto.comp ht)
  intro n
  exact dimH_le_of_hausdorffMeasure_ne_top (by simp [hy n])

omit [MeasurableSpace X] [BorelSpace X] in
theorem null_image_below_rank {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) (hs : dimH s < k) :
    volume (f '' s)=0 := by
  have hvol : (volume : Measure (Fin k → ℝ)) ≤ μH[(k:ℝ)] :=
    le_hausdorffMeasure _ _ 1 (by norm_num) (fun a _ => by
      simpa only [ENNReal.rpow_natCast,Fintype.card_fin] using Real.volume_pi_le_diam_pow a)
  have hdim := hf.dimH_image_le
  have hnull : μH[(k:ℝ)] (f '' s) = 0 := by
    simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt (d:=(k:ℝ≥0))
      (hdim.trans_lt hs)
  exact nonpos_iff_eq_zero.mp ((hvol _).trans_eq hnull)

/-- Hausdorff slicing for an arbitrary set and a Lipschitz observation.
If the dimension is smaller than the output rank, almost every fibre
is empty. Otherwise the bound is the exact nonnegative difference. -/
theorem dimH_fibre {k : ℕ} {s : Set X} {f : X → Fin k → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), dimH (fibre s f y) ≤ dimH s-k := by
  by_cases htop : dimH s=∞
  · simp [htop]
  by_cases hk : (k:ℝ≥0∞)≤dimH s
  · have hfin : dimH s-k ≠ ∞ := ne_top_of_le_ne_top htop tsub_le_self
    let u := (dimH s-k).toNNReal
    have he : (u:ℝ≥0∞)=dimH s-k := ENNReal.coe_toNNReal hfin
    have eq : (u:ℝ≥0∞)+k=dimH s := by rw [he,tsub_add_cancel_of_le hk]
    simpa only [he] using dimH_fibre_bound hf u eq.ge
  · have hnull := null_image_below_rank hf (lt_of_not_ge hk)
    have h : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), y∉f '' s := by
      exact ae_iff.mpr (by simpa using hnull)
    filter_upwards [h] with y hy
    have hε : fibre s f y=∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨x,hx.1,hx.2⟩
    simp [hε]

/-- The endpoint also holds for a map which is Lipschitz on each of
countably many source pieces, e.g. a locally Lipschitz map on a second
countable space. The bound uses the dimension of their union. -/
theorem dimH_fibre_countable {ι : Type*} [Countable ι] {k : ℕ} {s : ι → Set X} {f : X → Fin k → ℝ}
    (hf : ∀ n, ∃ L : ℝ≥0, LipschitzOnWith L f (s n)) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
      dimH (fibre (⋃ n,s n) f y) ≤ dimH (⋃ n,s n)-k := by
  have hAE := ae_all_iff.mpr fun n : ι => dimH_fibre (hf n).choose_spec
  filter_upwards [hAE] with y hy
  have e : fibre (⋃ n,s n) f y = ⋃ n, fibre (s n) f y := by
    unfold fibre; exact iUnion_inter _ _
  rw [e,dimH_iUnion]
  exact iSup_le fun n => (hy n).trans (tsub_le_tsub_right
    (dimH_mono (subset_iUnion s n)) _)

theorem essSup_fibre {k : ℕ} {s : ℕ → Set X} {f : X → Fin k → ℝ}
    (hf : ∀ n, ∃ L : ℝ≥0, LipschitzOnWith L f (s n)) :
    essSup (fun y => dimH (fibre (⋃ n,s n) f y)) (volume : Measure (Fin k → ℝ)) ≤
      dimH (⋃ n,s n)-k :=
  essSup_le_of_ae_le _ (dimH_fibre_countable hf)


/-- Intrinsic local Lipschitz version (the countable covering may be
taken relative to the source set itself). -/
theorem dimH_fibre_locally [SecondCountableTopology X] {k : ℕ} {s : Set X}
    {f : X → Fin k → ℝ} (hf : LocallyLipschitzOn s f) :
    ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)), dimH (fibre s f y) ≤ dimH s-k := by
  classical
  choose! K U hU hL using fun x hx => hf (x:=x) hx
  obtain ⟨t,hts,ht,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  haveI : Countable t := ht.to_subtype
  let Q (i : t) := s ∩ U i
  have hQ : ⋃ i,Q i = s := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨hit,hiU⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hx,hiU⟩
  have hLip (i : t) : ∃ C : ℝ≥0, LipschitzOnWith C f (Q i) :=
    ⟨K i,(hL i (hts i.property)).mono inter_subset_right⟩
  rw [←hQ]
  exact dimH_fibre_countable hLip

theorem essSup_fibre_locally [SecondCountableTopology X] {k : ℕ} {s : Set X}
    {f : X → Fin k → ℝ} (hf : LocallyLipschitzOn s f) :
    essSup (fun y => dimH (fibre s f y)) (volume : Measure (Fin k → ℝ)) ≤ dimH s-k :=
  essSup_le_of_ae_le _ (dimH_fibre_locally hf)


/-- The same bound with actual scalar Lebesgue measure, rather than a
one-coordinate presentation. -/
theorem scalar_dimH_fibre_locally [SecondCountableTopology X] {s : Set X} {f : X → ℝ}
    (hf : LocallyLipschitzOn s f) :
    ∀ᵐ y ∂(volume : Measure ℝ), dimH (s ∩ f ⁻¹' {y}) ≤ dimH s-1 := by
  let E := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hE : MeasurePreserving E (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  let F : X → Fin 1 → ℝ := fun x _ => f x
  have hF : LocallyLipschitzOn s F := by
    intro x hx
    obtain ⟨K,U,hU,hL⟩ := hf hx
    refine ⟨K,U,hU,fun a ha b hb => ?_⟩
    exact edist_pi_le_iff.mpr fun _ => hL ha hb
  have H := (hE.symm E).quasiMeasurePreserving.ae (dimH_fibre_locally hF)
  filter_upwards [H] with y hy
  have hEq : fibre s F (E.symm y) = s ∩ f ⁻¹' {y} := by
    ext x
    change (x∈s ∧ F x=E.symm y) ↔ (x∈s ∧ f x=y)
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h; have he := congrArg E h
      simpa [E,F] using he
    · intro h
      apply E.injective
      simpa [E,F] using h
  rwa [hEq, Nat.cast_one] at hy

end ConditionalPowers.Coarea
