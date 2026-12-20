import SpectralThresholds.Integrate

/-! The infimum is taken over all finite spectral sums, with ties
and unattained infima allowed. An explicit summable slack suffices. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

open scoped Topology

def achieved (μ : Measure α) (T : α → α) (e : α → ℂ) (m : ℕ) : Set ℝ :=
  {r | ∃ F : Packet μ T, F.freq.card ≤ m ∧ squaredError e F = r}

def bestSq (μ : Measure α) (T : α → α) (e : α → ℂ) (m : ℕ) :=
  sInf (achieved μ T e m)

variable (μ : Measure α) (T : α → α) (e : α → ℂ)

lemma achieved_nonempty (m : ℕ) : (achieved μ T e m).Nonempty := by
  let F : Packet μ T :=
    ⟨∅, fun _ _ => 0, by simp, by simp, by simp⟩
  exact ⟨_, F, by simp [F], rfl⟩

lemma achieved_lower (m : ℕ) : 0 ∈ lowerBounds (achieved μ T e m) := by
  rintro _ ⟨F,_,rfl⟩
  exact squaredError_nonneg e F

lemma best_nonneg (m : ℕ) : 0 ≤ bestSq μ T e m :=
  le_csInf (achieved_nonempty μ T e m) (fun _ hx => achieved_lower μ T e m hx)

lemma best_antitone : Antitone (bestSq μ T e) := by
  intro m n hmn
  apply le_csInf (achieved_nonempty μ T e m)
  rintro _ ⟨F, hc, rfl⟩
  exact csInf_le ⟨0, achieved_lower μ T e n⟩ ⟨F, hc.trans hmn, rfl⟩

lemma approximate (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Packet μ T, F.freq.card ≤ m ∧ squaredError e F ≤ bestSq μ T e m + δ := by
  obtain ⟨r, ⟨F, hc, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (achieved_nonempty μ T e m)
      (lt_add_of_pos_right (bestSq μ T e m) hδ)
  exact ⟨F, hc, hr.le⟩

variable {μ T e} {b : ℕ} [IsFiniteMeasure μ]

theorem periodic_of_summable (he : Coordinate μ T b e) (hinj : Injective e)
    (hs : Summable (bestSq μ T e)) :
    ∀ᵐ x ∂μ, ∃ h : ℕ, 0 < h ∧ T^[h] x = x := by
  let s (m : ℕ) := bestSq μ T e m + (1 / 2 : ℝ)^m
  have hn (m) : 0 ≤ s m := add_nonneg (best_nonneg _ _ _ _) (by positivity)
  have hm : Antitone s := by
    intro m n hmn
    exact add_le_add (best_antitone μ T e hmn)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn)
  have hf : Summable s :=
    hs.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  exact periodic_of_envelope he hinj hn (fun _ _ _ h => hm h) hf
    (fun m _ => approximate μ T e m (by positivity))

end SpectralThresholds
