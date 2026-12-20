import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A bounded error has a nonnegligible relative effect only along a
subsequence on which the scale stays bounded. -/

noncomputable section
namespace RareLevels
open Filter Topology

variable {R f : ℕ → ℝ} {c C B : ℝ}

theorem bounded_obstruction (hc : 0 < c) (hr : ∀ n, c ≤ R n)
    (hf : ∀ n, |f n| ≤ C)
    (hn : ¬ Tendsto (fun n => f n/R n) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ B η : ℝ, 0 < η ∧
      (∀ n, R (u n) ≤ B) ∧ ∀ n, η ≤ |f (u n)| := by
  rw [Metric.tendsto_nhds] at hn
  simp only [Real.dist_eq,sub_zero] at hn
  obtain ⟨η,hh⟩ := not_forall.mp hn
  obtain ⟨hη,hnot⟩ := Classical.not_imp.mp hh
  have hbad : ∃ᶠ n in atTop, η ≤ |f n/R n| := by
    simpa only [not_lt] using not_eventually.mp hnot
  obtain ⟨u,hu,h⟩ := extraction_of_frequently_atTop hbad
  have hv (n : ℕ) : η*R (u n) ≤ |f (u n)| := by
    have h₀ := hc.trans_le (hr (u n))
    have h₁ := h n
    rw [abs_div,abs_of_pos h₀] at h₁
    exact (le_div_iff₀ h₀).mp h₁
  refine ⟨u,hu,C/η,η*c,mul_pos hη hc,?_,?_⟩
  · intro n
    rw [le_div_iff₀ hη,mul_comm]
    exact (hv n).trans (hf _)
  · exact fun n => (mul_le_mul_of_nonneg_left (hr (u n)) hη.le).trans (hv n)

theorem bounded_recovery (hc : 0 < c) (hr : ∀ n, c ≤ R n)
    (h : Tendsto (fun n => f n/R n) atTop (𝓝 0)) {u : ℕ → ℕ} (hu : StrictMono u)
    (hb : ∀ n, R (u n) ≤ B) : Tendsto (f ∘ u) atTop (𝓝 0) := by
  have hB := (hc.trans_le (hr (u 0))).trans_le (hb 0)
  have hh := h.comp hu.tendsto_atTop
  rw [Metric.tendsto_nhds] at hh ⊢
  intro δ hδ
  refine (hh (δ/B) (div_pos hδ hB)).mono fun n hn => ?_
  have h₁ := hc.trans_le (hr (u n))
  simp only [Function.comp_apply,Real.dist_eq,sub_zero,abs_div,abs_of_pos h₁] at hn ⊢
  have h₂ := (div_lt_iff₀ h₁).mp hn
  exact h₂.trans_le ((mul_le_mul_of_nonneg_left (hb n) (div_pos hδ hB).le).trans_eq
    (div_mul_cancel₀ δ hB.ne'))

theorem incompatible {η : ℝ} (hη : 0 < η) (h : ∀ᶠ n in atTop, η ≤ |f n|)
    (ht : Tendsto f atTop (𝓝 0)) : False := by
  have h₁ := le_of_tendsto_of_tendsto tendsto_const_nhds ht.abs h
  rw [abs_zero] at h₁
  exact hη.not_ge h₁

end RareLevels
