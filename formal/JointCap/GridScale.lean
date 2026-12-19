import JointCap.GridMinimumCore

/-! The one-scale squeeze is independent of the order. The first input
is the entropy of the true image, the second the stopped histogram,
and the third the supremum of the pressure zeros. -/

noncomputable section

open Real Filter Topology

namespace JointCap

variable {ι : Type*} {K : Set ι} {f : ι → ℝ → ℝ} {b g : ℝ → ι → ℝ}
  {H L C d n : ℝ}

def scaleValue (K : Set ι) (g : ℝ → ι → ℝ) (n : ℝ) : ℝ :=
  sInf (g n '' K)

def clippedScore (H L : ℝ) (b : ℝ → ι → ℝ) (n : ℝ) (i : ι) : ℝ :=
  max (b n i - L) 0 / (n + H)

def OneScaleFormula (u : ℝ → ℝ) (d : ℝ) : Prop :=
  sSup (u '' Set.Ici 1) = d ∧ Tendsto u atTop (𝓝 d)

structure ScaleWindow (K : Set ι) (f : ι → ℝ → ℝ) (b g : ℝ → ι → ℝ)
    (H L C : ℝ) : Prop where
  time : 0 ≤ H
  compare : ∀ n ≥ (1 : ℝ), ∀ i ∈ K,
    |f i n - b n i| ≤ C ∧ clippedScore H L b n i ≤ g n i ∧ g n i ≤ b n i / n

theorem ScaleWindow.nonneg (h : ScaleWindow K f b g H L C)
    (hn : 1 ≤ n) (i : ι) : 0 ≤ clippedScore H L b n i :=
  div_nonneg (le_max_right _ _) (add_nonneg (zero_le_one.trans hn) h.time)

theorem ScaleWindow.bdd (h : ScaleWindow K f b g H L C) (hn : 1 ≤ n) :
    BddBelow (g n '' K) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact (h.nonneg hn i).trans (h.compare n hn i hi).2.1

theorem ScaleWindow.bounds (h : ScaleWindow K f b g H L C) (hne : K.Nonempty)
    (hn : 1 ≤ n) :
    (infEntropyRate K f n * n - (C + L)) / (n + H) ≤ scaleValue K (clippedScore H L b) n ∧
    scaleValue K (clippedScore H L b) n ≤ scaleValue K g n ∧
    scaleValue K g n ≤ infEntropyRate K f n + C / n := by
  have hn' := zero_lt_one.trans_le hn
  have hb : BddBelow ((fun i => f i n / n) '' K) := by
    refine ⟨-C / n, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨he, hl, hu⟩ := h.compare n hn i hi
    have hp := (le_div_iff₀ hn').mp ((h.nonneg hn i).trans (hl.trans hu))
    exact (div_le_div_iff_of_pos_right hn').mpr (by linarith only [hp, (abs_le.mp he).1])
  have hc : BddBelow (clippedScore H L b n '' K) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact h.nonneg hn i
  refine ⟨le_csInf (hne.image _) ?_, le_csInf (hne.image _) ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    have he := (abs_le.mp (h.compare n hn i hi).1).2
    have hs : infEntropyRate K f n ≤ f i n / n := csInf_le hb ⟨i, hi, rfl⟩
    apply div_le_div_of_nonneg_right _ (add_nonneg hn'.le h.time)
    exact le_trans (by linarith only [(le_div_iff₀ hn').mp hs, he]) (le_max_left _ _)
  · rintro _ ⟨i, hi, rfl⟩
    exact le_trans (csInf_le hc ⟨i, hi, rfl⟩) (h.compare n hn i hi).2.1
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨he, _, hu⟩ := h.compare n hn i hi
    have hg : scaleValue K g n ≤ g n i := csInf_le (h.bdd hn) ⟨i, hi, rfl⟩
    apply (sub_le_sub (hg.trans hu) (le_refl (C / n))).trans
    rw [← sub_div]
    exact (div_le_div_iff_of_pos_right hn').mpr (by linarith only [(abs_le.mp he).1])

theorem ScaleWindow.limits (h : ScaleWindow K f b g H L C) (hne : K.Nonempty)
    (ht : Tendsto (infEntropyRate K f) atTop (𝓝 d)) :
    Tendsto (scaleValue K (clippedScore H L b)) atTop (𝓝 d) ∧
    Tendsto (scaleValue K g) atTop (𝓝 d) := by
  have hu : Tendsto (fun n : ℝ => infEntropyRate K f n + C / n) atTop (𝓝 d) := by
    simpa using ht.add (entropyGap_rate C)
  have hl : Tendsto (fun n : ℝ => (infEntropyRate K f n * n - (C + L)) / (n + H))
      atTop (𝓝 d) := by
    have he : Tendsto (fun n : ℝ => (infEntropyRate K f n - (C + L) / n) / (1 + H / n))
        atTop (𝓝 d) := by
      simpa using (ht.sub (entropyGap_rate (C + L))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (entropyGap_rate H)) (by simp)
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [show 1 + H / n = (n + H) / n by rw [add_div, div_self hn.ne'],
      div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hn.ne']
  have he := (eventually_ge_atTop (1 : ℝ)).mono fun _ hn => h.bounds hne hn
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2.1.trans hh.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (he.mono fun _ hh => hh.1.trans hh.2.1) (he.mono fun _ hh => hh.2.2)⟩

theorem oneScaleFormula_of_limit {u : ℝ → ℝ} (ht : Tendsto u atTop (𝓝 d))
    (hu : ∀ n ≥ (1 : ℝ), u n ≤ d) : OneScaleFormula u d := by
  have hle : ∀ x ∈ u '' Set.Ici 1, x ≤ d := by
    rintro _ ⟨n, hn, rfl⟩
    exact hu n hn
  refine ⟨le_antisymm (csSup_le ⟨u 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ hle) ?_, ht⟩
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  exact le_csSup ⟨d, hle⟩ ⟨n, hn, rfl⟩

/-- The only extra step for a supremum is to rule out a strict
overshoot at a single time, uniformly over all observations. -/
theorem ScaleWindow.formula (h : ScaleWindow K f b g H L C) (hne : K.Nonempty)
    (hd : 0 ≤ d) (ht : Tendsto (infEntropyRate K f) atTop (𝓝 d))
    (hcap : ∀ n ≥ (1 : ℝ), ∀ v ≥ (0 : ℝ), (∀ i ∈ K, v < g n i) → v ≤ d) :
    OneScaleFormula (scaleValue K (clippedScore H L b)) d ∧
    OneScaleFormula (scaleValue K g) d := by
  have hu (n : ℝ) (hn : 1 ≤ n) : scaleValue K g n ≤ d := by
    by_contra! hlt
    obtain ⟨v, hv, hv'⟩ := exists_between hlt
    exact hv.not_ge (hcap n hn v (hd.trans hv.le)
      (fun i hi => hv'.trans_le (csInf_le (h.bdd hn) ⟨i, hi, rfl⟩)))
  obtain ⟨hl, hg⟩ := h.limits hne ht
  exact ⟨oneScaleFormula_of_limit hl (fun n hn => (h.bounds hne hn).2.1.trans (hu n hn)),
    oneScaleFormula_of_limit hg hu⟩

end JointCap
