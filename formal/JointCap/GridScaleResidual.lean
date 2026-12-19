import JointCap.GridScaleAccuracy

/-! A posteriori discrepancies from the observed clipped score.
The family can be restricted before taking the infimum, in particular
to one specified observation. -/

noncomputable section

namespace JointCap

variable {ι : Type*} {K S : Set ι} {f : ι → ℝ → ℝ} {b g : ℝ → ι → ℝ}
  {H L C n D : ℝ} {i : ι}

def ScaleDeviation (n H L C D U A G : ℝ) : Prop :=
  0 ≤ A ∧ A ≤ G ∧ G - A ≤ (H * D + L) / n ∧
    |U - A| ≤ (H * D + L + C) / n ∧ |U - G| ≤ (H * D + L + C) / n

theorem ScaleWindow.restrict (h : ScaleWindow K f b g H L C) (hs : S ⊆ K) :
    ScaleWindow S f b g H L C :=
  ⟨h.time, fun n hn i hi => h.compare n hn i (hs hi)⟩

theorem ScaleWindow.current_error (h : ScaleWindow K f b g H L C)
    (hne : K.Nonempty) (hn : 1 ≤ n) :
    let A := scaleValue K (clippedScore H L b) n
    ScaleDeviation n H L C A (infEntropyRate K f n) A (scaleValue K g n) := by
  let U := infEntropyRate K f n
  let A := scaleValue K (clippedScore H L b) n
  let G := scaleValue K g n
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨ha, ho, hw, hl, hu⟩ := h.tight hne hn
  have hp : 0 ≤ H * A + L := (mul_nonneg hn'.le (sub_nonneg.mpr ho)).trans hw
  have hlo : G - U ≤ (H * A + L + C) / n :=
    (le_div_iff₀ hn').mpr (by linarith only [hl, hp])
  have hhi : U - A ≤ (H * A + L + C) / n :=
    (le_div_iff₀ hn').mpr (by linarith only [hu])
  refine ⟨ha, ho, ?_, abs_le.mpr ⟨?_, hhi⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (le_div_iff₀ hn').mpr (by linarith only [hw])
  · linarith only [hlo, ho]
  · linarith only [hlo]
  · linarith only [hhi, ho]

theorem ScaleWindow.current_error_at (h : ScaleWindow K f b g H L C)
    (hi : i ∈ K) (hn : 1 ≤ n) :
    let A := clippedScore H L b n i
    ScaleDeviation n H L C A (f i n / n) A (g n i) := by
  have hs := h.restrict (Set.singleton_subset_iff.mpr hi)
  simpa [infEntropyRate, scaleValue] using hs.current_error (Set.singleton_nonempty i) hn

theorem ScaleAccuracy.singleton (h : ScaleAccuracy {i} f b g H L C D) (hn : 1 ≤ n) :
    g n i ≤ D ∧ ScaleDeviation n H L C D (f i n / n) (clippedScore H L b n i) (g n i) := by
  have he := h n hn
  simp only [infEntropyRate, scaleValue, Set.image_singleton, csInf_singleton] at he
  exact ⟨he.2.2.1, he.1, he.2.1, he.2.2.2⟩

end JointCap
