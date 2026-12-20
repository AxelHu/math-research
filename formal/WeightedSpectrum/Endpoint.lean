import WeightedSpectrum.Faces

/-! Large penalties force all maximizers below any level strictly
above the zero-cost maximum. This also handles the capped formula
for orders close to one. -/

noncomputable section
namespace WeightedSpectrum.Rates

open Set Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : Set E} (p : Rates K)

/-- An unrestricted optimization over all laws. -/
def pressure (c : ℝ) := sSup (p.raw c '' K)

/-- Optimization with the dimension cap imposed before charging cost. -/
def value (S : Set E) (c : ℝ) := sSup (p.capped c '' S)

/-- Reference value on the zero-cost face. -/
def endpoint := sSup (p.d '' p.zeroFace)

theorem zero_eq {x : E} (hx : x ∈ K) (hz : p.z x = 0)
    (hmax : IsMaxOn p.d p.zeroFace x) : p.d x = p.endpoint := by
  have hg : IsGreatest (p.d '' p.zeroFace) (p.d x) := by
    refine ⟨⟨x, p.zero_mem.mpr ⟨hx, hz⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact hg.csSup_eq.symm

theorem raw_eq {c : ℝ} {x : E} (hx : x ∈ K)
    (hmax : IsMaxOn (p.raw c) K x) : p.raw c x = p.pressure c := by
  have hg : IsGreatest (p.raw c '' K) (p.raw c x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact hg.csSup_eq.symm

theorem capped_eq {c : ℝ} {x : E} {S : Set E}
    (hs : S ⊆ K) (hx : x ∈ S) (hmax : IsMaxOn (p.capped c) K x) :
    p.capped c x = p.value S c := by
  have hg : IsGreatest (p.capped c '' S) (p.capped c x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax (hs hy)
  exact hg.csSup_eq.symm

theorem cap_le_raw (c : ℝ) (x : E) : p.capped c x ≤ p.raw c x :=
  sub_le_sub (min_le_right 1 (p.d x)) le_rfl

theorem best_small {c : ℝ} {x : E} (hmax : IsMaxOn (p.raw c) K x)
    (hsmall : p.d x ≤ 1) : IsMaxOn (p.capped c) K x := by
  refine isMaxOn_iff.mpr fun y hy => (p.cap_le_raw c y).trans ?_
  have eq : p.capped c x = p.raw c x := by rw [capped, min_eq_right hsmall, raw]
  rw [eq]
  exact hmax hy

/-- Uniform penalty threshold. Even competitors merely attaining
the zero-cost score must stay below the specified higher level. -/
theorem exclude_high {b : ℝ} (hb : p.endpoint < b) :
    ∀ᶠ c in atTop, ∀ x ∈ K, p.endpoint ≤ p.raw c x → p.d x < b := by
  let L := K ∩ p.d ⁻¹' Ici b
  by_cases he : L.Nonempty
  · obtain ⟨w, hw, hm⟩ :=
      (p.lower.mono (show L ⊆ K from inter_subset_left)).exists_isMinOn he
        (p.upper.isCompact_inter_preimage_Ici p.compact b)
    have hp : 0 < p.z w := by
      refine lt_of_le_of_ne (p.nonneg w hw.1) ?_
      intro hz
      have hw0 : w ∈ p.zeroFace := p.zero_mem.mpr ⟨hw.1, hz.symm⟩
      have bound : BddAbove (p.d '' p.zeroFace) :=
        (p.upper.bddAbove_of_isCompact p.compact).mono (image_mono inter_subset_left)
      have hwb : b ≤ p.d w := hw.2
      exact hb.not_ge (hwb.trans (le_csSup bound ⟨w, hw0, rfl⟩))
    obtain ⟨M, hM⟩ := p.upper.bddAbove_of_isCompact p.compact
    filter_upwards [eventually_gt_atTop ((M - p.endpoint) / p.z w),
      eventually_gt_atTop (0 : ℝ)] with c hc hc₀ x hx h
    by_contra! hxb
    have hcost : p.z w ≤ p.z x := hm (show x ∈ L from ⟨hx, hxb⟩)
    have hi : p.d x ≤ M := hM ⟨x, hx, rfl⟩
    unfold raw at h
    linarith only [hi, h, (div_lt_iff₀ hp).mp hc, mul_le_mul_of_nonneg_left hcost hc₀.le]
  · exact Eventually.of_forall fun _ x hx _ => lt_of_not_ge fun h =>
      he ⟨x, hx, h⟩

variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem endpoint_le {c : ℝ} (hc : 0 < c) : p.endpoint ≤ p.pressure c := by
  obtain ⟨x, hx, hz, hmax⟩ := p.best_zero
  obtain ⟨y, hy, hm⟩ := p.best_raw hc
  rw [← p.raw_eq hy.1 hm, ← p.zero_eq hx.1 hz hmax]
  simpa only [raw, hz, mul_zero, sub_zero] using (show p.raw c x ≤ p.raw c y from hm hx.1)

theorem pressure_limit : Tendsto p.pressure atTop (𝓝 p.endpoint) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact ha.trans_le (p.endpoint_le hc)
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ), p.exclude_high hb] with c hc ht
    obtain ⟨x, hx, hm⟩ := p.best_raw hc
    have eq := p.raw_eq hx.1 hm
    have hi := ht x hx.1 (eq.symm ▸ p.endpoint_le hc)
    rw [← eq, raw]
    exact (sub_le_self _ (mul_nonneg hc.le (p.nonneg x hx.1))).trans_lt hi

theorem below_cap (h : p.endpoint < 1) :
    ∀ᶠ c in atTop, p.value (extremePoints ℝ K) c = p.pressure c ∧
       p.value K c = p.pressure c ∧ p.pressure c < 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), p.exclude_high h] with c hc ht
  obtain ⟨x, hx, hm⟩ := p.best_raw hc
  have eq := p.raw_eq hx.1 hm
  have hi := ht x hx.1 (eq.symm ▸ p.endpoint_le hc)
  have him := p.best_small hm hi.le
  rw [← p.capped_eq extremePoints_subset hx him, ← p.capped_eq Subset.rfl hx.1 him,
    ← eq, capped, min_eq_right hi.le, raw]
  exact ⟨rfl, rfl, (sub_le_self _ (mul_nonneg hc.le (p.nonneg x hx.1))).trans_lt hi⟩

theorem saturated (h : 1 ≤ p.endpoint) {c : ℝ} (hc : 0 ≤ c) :
    p.value (extremePoints ℝ K) c = 1 ∧ p.value K c = 1 := by
  obtain ⟨x, hx, hz, hmax⟩ := p.best_zero
  have dx : 1 ≤ p.d x := h.trans_eq (p.zero_eq hx.1 hz hmax).symm
  have eq : p.capped c x = 1 := by rw [capped, min_eq_left dx, hz, mul_zero, sub_zero]
  have hm : IsMaxOn (p.capped c) K x := by
    refine isMaxOn_iff.mpr fun y hy => ?_
    rw [eq, capped]
    exact (sub_le_self _ (mul_nonneg hc (p.nonneg y hy))).trans (min_le_left _ _)
  exact ⟨(p.capped_eq extremePoints_subset hx hm).symm.trans eq,
    (p.capped_eq Subset.rfl hx.1 hm).symm.trans eq⟩

theorem value_limit :
    Tendsto (p.value (extremePoints ℝ K)) atTop (𝓝 (min 1 p.endpoint)) := by
  rcases lt_or_ge p.endpoint 1 with h | h
  · rw [min_eq_right h.le]
    exact p.pressure_limit.congr' (p.below_cap h |>.mono fun _ hc => hc.1.symm)
  · rw [min_eq_left h]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono
      fun _ hc => (p.saturated h hc).1.symm)

end WeightedSpectrum.Rates
