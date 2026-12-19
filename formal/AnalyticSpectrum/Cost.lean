import AnalyticSpectrum.Prefix

/-! Relative-entropy cost per unit duration for an incomplete return code. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I C : Type*} {p ℓ : I → ℝ}

theorem word_cost_le (hp : ∀ i, 0 < p i) (hl : ∀ i, 0 < ℓ i)
    {K : ℝ} (hK : ∀ i, -log (p i) / ℓ i ≤ K) (w : List I) :
    -log (wordMass p w) ≤ K * duration ℓ w := by
  induction w with
  | nil => simp [wordMass, duration]
  | cons i w ih =>
    change -log (p i * wordMass p w) ≤ K * (ℓ i + duration ℓ w)
    rw [log_mul (hp i).ne' (wordMass_pos hp w).ne', neg_add, mul_add]
    exact add_le_add ((div_le_iff₀ (hl i)).mp (hK i)) ih

variable [Fintype C] {a : C → ℝ} {w : C → List I}

def meanDuration (a : C → ℝ) (ℓ : I → ℝ) (w : C → List I) : ℝ :=
  ∑ i, a i * duration ℓ (w i)

def codeCost (a : C → ℝ) (p ℓ : I → ℝ) (w : C → List I) : ℝ :=
  KL a (fun i => wordMass p (w i)) / meanDuration a ℓ w

theorem meanDuration_pos (ha : IsLaw a) (hl : ∀ i, 0 < ℓ i) (hne : ∀ i, w i ≠ []) :
    0 < meanDuration a ℓ w := by
  obtain ⟨i, hi⟩ := ha.exists_pos
  exact sum_pos' (fun j _ => mul_nonneg (ha.nonneg j) (duration_nonneg hl (w j)))
    ⟨i, mem_univ i, mul_pos hi (duration_pos hl (hne i))⟩

theorem Shannon_nonneg (ha : IsLaw a) : 0 ≤ Shannon a := by
  apply neg_nonneg.mpr
  exact sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (ha.nonneg i) (log_nonpos (ha.nonneg i) (ha.le_one i))

theorem KL_word_upper (ha : IsLaw a) (hp : ∀ i, 0 < p i) (hl : ∀ i, 0 < ℓ i)
    {K : ℝ} (hK : ∀ i, -log (p i) / ℓ i ≤ K) (w : C → List I) :
    KL a (fun i => wordMass p (w i)) ≤ K * meanDuration a ℓ w := by
  rw [KL_expand a (fun i => wordMass_pos hp (w i))]
  calc
    _ ≤ 0 - ∑ i, a i * log (wordMass p (w i)) :=
      sub_le_sub (neg_nonpos.mpr (Shannon_nonneg ha)) le_rfl
    _ = ∑ i, a i * -log (wordMass p (w i)) := by simp [mul_neg, sum_neg_distrib]
    _ ≤ ∑ i, a i * (K * duration ℓ (w i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (word_cost_le hp hl hK (w i)) (ha.nonneg i)
    _ = K * meanDuration a ℓ w := by
      rw [meanDuration, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem KL_word_lower (ha : IsLaw a) (hpos : ∀ i, 0 < p i) (w : C → List I) :
    1 - ∑ i, wordMass p (w i) ≤ KL a (fun i => wordMass p (w i)) := by
  have h := KL_mass_bound ha.nonneg (fun i => (wordMass_pos hpos (w i)).le)
    (fun i _ => wordMass_pos hpos (w i))
  rwa [ha.total] at h

/-- The loss rate is bounded by the maximum one-letter loss rate. -/
theorem code_cost_bounds [Fintype I] [Nonempty I] (ha : IsLaw a) (hp : IsLaw p)
    (hpos : ∀ i, 0 < p i) (hl : ∀ i, 0 < ℓ i) (hf : PrefixCode w)
    (hne : ∀ i, w i ≠ []) :
    0 < meanDuration a ℓ w ∧ 0 ≤ codeCost a p ℓ w ∧
    codeCost a p ℓ w ≤ univ.sup' univ_nonempty (fun i => -log (p i) / ℓ i) := by
  have hm := meanDuration_pos ha hl hne
  have hcost := (sub_nonneg.mpr (prefix_mass_le hp hf)).trans (KL_word_lower ha hpos w)
  refine ⟨hm, div_nonneg hcost hm.le, (div_le_iff₀ hm).mpr ?_⟩
  exact KL_word_upper ha hpos hl
    (fun i => le_sup' (fun j => -log (p j) / ℓ j) (mem_univ i)) w

end AnalyticSpectrum
