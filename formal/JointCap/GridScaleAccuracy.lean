import JointCap.GridScale

/-! Quantitative comparisons at the same time. The estimates control
the discrepancies between three finite-time quantities. They impose
no rate for convergence from below to the limiting dimension. -/

noncomputable section

open Real

namespace JointCap

variable {ι : Type*} {K : Set ι} {f : ι → ℝ → ℝ} {b g : ℝ → ι → ℝ}
  {H L C n D d : ℝ}

/-- U is the infimum of the true entropy ratios. A and G are the
clipped grid value and the optimal pressure value, minimized over
observations. D is any uniform upper bound for G. -/
def ScaleAccuracy (K : Set ι) (f : ι → ℝ → ℝ) (b g : ℝ → ι → ℝ)
    (H L C D : ℝ) : Prop :=
  ∀ n ≥ (1 : ℝ),
    let U := infEntropyRate K f n
    let A := scaleValue K (clippedScore H L b) n
    let G := scaleValue K g n
    0 ≤ A ∧ A ≤ G ∧ G ≤ D ∧ G - A ≤ (H * D + L) / n ∧
      |U - A| ≤ (H * D + L + C) / n ∧ |U - G| ≤ (H * D + L + C) / n

/-- The comparison of the two stopped scores uses only their common
histogram. The transfer error C occurs only for the true law. -/
theorem ScaleWindow.tight (h : ScaleWindow K f b g H L C) (hne : K.Nonempty)
    (hn : 1 ≤ n) :
    let U := infEntropyRate K f n
    let A := scaleValue K (clippedScore H L b) n
    let G := scaleValue K g n
    0 ≤ A ∧ A ≤ G ∧ n * (G - A) ≤ H * A + L ∧
      n * G - C ≤ n * U ∧ n * U ≤ (n + H) * A + L + C := by
  have hn' := zero_lt_one.trans_le hn
  have ht := add_pos_of_pos_of_nonneg hn' h.time
  obtain ⟨hl, ho, hu⟩ := h.bounds hne hn
  have hs : (scaleValue K g n * n - L) / (n + H) ≤ scaleValue K (clippedScore H L b) n := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    have he : scaleValue K g n ≤ g n i := csInf_le (h.bdd hn) ⟨i, hi, rfl⟩
    have hb := (le_div_iff₀ hn').mp (he.trans (h.compare n hn i hi).2.2)
    exact div_le_div_of_nonneg_right
      ((sub_le_sub hb (le_refl L)).trans (le_max_left _ _)) ht.le
  refine ⟨le_csInf (hne.image _) ?_, ho, ?_, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact h.nonneg hn i
  · linarith only [(div_le_iff₀ ht).mp hs]
  · rw [← sub_le_iff_le_add'] at hu
    linarith only [(le_div_iff₀ hn').mp hu]
  · linarith only [(div_le_iff₀ ht).mp hl]

theorem ScaleWindow.accuracy (h : ScaleWindow K f b g H L C) (hne : K.Nonempty)
    (hD : ∀ n ≥ (1 : ℝ), scaleValue K g n ≤ D) :
    ScaleAccuracy K f b g H L C D := by
  intro n hn
  let U := infEntropyRate K f n
  let A := scaleValue K (clippedScore H L b) n
  let G := scaleValue K g n
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨ha, ho, hw, hl, hu⟩ := h.tight hne hn
  have hs : H * A ≤ H * D := mul_le_mul_of_nonneg_left (ho.trans (hD n hn)) h.time
  have hp : 0 ≤ H * D + L :=
    (mul_nonneg hn'.le (sub_nonneg.mpr ho)).trans
      (hw.trans (add_le_add_left hs _))
  have hlo : G - U ≤ (H * D + L + C) / n :=
    (le_div_iff₀ hn').mpr (by linarith only [hl, hp])
  have hhi : U - A ≤ (H * D + L + C) / n :=
    (le_div_iff₀ hn').mpr (by linarith only [hu, hs])
  refine ⟨ha, ho, hD n hn, ?_, abs_le.mpr ⟨?_, hhi⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (le_div_iff₀ hn').mpr (by linarith only [hw, hs])
  · linarith only [hlo, ho]
  · linarith only [hlo]
  · linarith only [hhi, ho]

/-- A bound for one fixed observation suffices to control all minima.
This also proves boundedness when the limiting dimension vanishes. -/
theorem ScaleWindow.anchor (h : ScaleWindow K f b g H L C)
    {i : ι} (hi : i ∈ K) (B : ℝ) (hf : ∀ n ≥ (1 : ℝ), f i n ≤ D * n + B)
    (hn : 1 ≤ n) : scaleValue K g n ≤ D + |B + C| / n := by
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨he, _, hu⟩ := h.compare n hn i hi
  have hb : b n i ≤ D * n + |B + C| := by
    linarith only [(abs_le.mp he).1, hf n hn, le_abs_self (B + C)]
  have hg : scaleValue K g n ≤ g n i := csInf_le (h.bdd hn) ⟨i, hi, rfl⟩
  apply (hg.trans hu).trans
  exact ((div_le_div_iff_of_pos_right hn').mpr hb).trans_eq
    (by rw [add_div, mul_div_cancel_right₀ _ hn'.ne'])

theorem ScaleWindow.anchor_accuracy (h : ScaleWindow K f b g H L C)
    {i : ι} (hi : i ∈ K) (B : ℝ) (hf : ∀ n ≥ (1 : ℝ), f i n ≤ D * n + B) :
    ScaleAccuracy K f b g H L C (D + |B + C|) := by
  apply h.accuracy ⟨i, hi⟩
  intro n hn
  exact (h.anchor hi B hf hn).trans
    (add_le_add_right (div_le_self (abs_nonneg _) hn) _)

/-- The real supremum can be used as a cap even at d = 0 because
boundedness has been proved independently. -/
theorem ScaleWindow.dimension_accuracy (h : ScaleWindow K f b g H L C)
    (hne : K.Nonempty) (ha : ScaleAccuracy K f b g H L C D)
    (hf : OneScaleFormula (scaleValue K g) d) :
    ScaleAccuracy K f b g H L C d := by
  have hb : BddAbove (scaleValue K g '' Set.Ici 1) := by
    refine ⟨D, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (ha n hn).2.2.1
  apply h.accuracy hne
  exact fun n hn => (le_csSup hb ⟨n, hn, rfl⟩).trans_eq hf.1

theorem ScaleWindow.raise_cap (h : ScaleWindow K f b g H L C) (hne : K.Nonempty)
    (ha : ScaleAccuracy K f b g H L C d) (hd : d ≤ D) :
    ScaleAccuracy K f b g H L C D :=
  h.accuracy hne fun n hn => (ha n hn).2.2.1.trans hd

end JointCap
