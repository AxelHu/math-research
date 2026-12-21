import EntropySlopes.Noise

/-!
# Deterministic rounding by a mean-value sample

In every interval, sample the derivative of entropy plus sixteen
times the derivative of the deficit. The comparison to a point two
steps earlier pays both for this sample and for rounding to an integer.
-/

open Finset

noncomputable section

namespace EntropySlopes
namespace NoiseCurve

variable {d : ℕ} (A : NoiseCurve d)

/-- Start two steps early so the first two intervals have predecessors. -/
def left (i : ℕ) := ((i:ℝ) - 2)/8

def average (F : ℝ → ℝ) (i : ℕ) := 8 * (F (left (i+1)) - F (left i))

theorem sample {F f : ℝ → ℝ} (h : ∀ t, HasDerivAt F (f t) t) (i : ℕ) :
    ∃ u ∈ Set.Ioo (left i) (left (i+1)), f u = average F i := by
  have hdiff : left (i+1) - left i = 1/8 := by
    unfold left
    push_cast
    ring
  have hi : left i < left (i+1) := by linarith
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F f hi
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  rw [hdiff] at he
  exact ⟨u,hu,he.trans (by unfold average; ring)⟩

def mean (i : ℕ) := average A.entropy i

def paid (i : ℕ) := average A.deficit (i+2)

theorem mean_mem (i : ℕ) : A.mean i ∈ Set.Icc (0:ℝ) d := by
  obtain ⟨u,_,hu⟩ := sample A.entropy_deriv i
  rw [mean, ← hu]
  exact A.slope_bounds u

theorem paid_nonneg (i : ℕ) : 0 ≤ A.paid i := by
  obtain ⟨u,_,hu⟩ := sample A.deficit_deriv (i+2)
  rw [paid, ← hu]
  exact A.rate_nonneg u

theorem mixed_sample (i : ℕ) :
    ∃ u ∈ Set.Ioo (left (i+2)) (left (i+3)),
      A.slope u + 16 * A.rate u = A.mean (i+2) + 16 * A.paid i := by
  have h (v : ℝ) : HasDerivAt (fun t => A.entropy t + 16*A.deficit t)
      (A.slope v + 16*A.rate v) v :=
    (A.entropy_deriv v).add ((A.deficit_deriv v).const_mul 16)
  obtain ⟨u,hu,he⟩ := sample h (i+2)
  exact ⟨u,hu,he.trans (by unfold mean paid average; ring)⟩

/-- One local estimate gives variation in one step and rounding in two. -/
theorem round_mean (i : ℕ) :
    A.mean (i+1) ≤ A.mean (i+2) + 16*A.paid i ∧
    ∃ k : ℤ, |A.mean (i+2) - (k:ℝ)| ≤
      32 * (A.mean (i+2) - A.mean i + 16*A.paid i) + 16*A.paid i := by
  obtain ⟨u,⟨h₁,h₂⟩,he⟩ := A.mixed_sample i
  obtain ⟨t,⟨h₃,h₄⟩,ht⟩ := sample A.entropy_deriv i
  obtain ⟨v,⟨h₅,h₆⟩,hv⟩ := sample A.entropy_deriv (i+1)
  unfold left at h₁ h₂ h₃ h₄ h₅ h₆
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆
  have hvu : v ≤ u := by linarith
  have htu : t ≤ u := by linarith
  have hp := A.variance_nonneg u
  have hr := A.rate_nonneg u
  have hm : 0 ≤ A.paid i := A.paid_nonneg i
  change A.slope t = A.mean i at ht
  change A.slope v = A.mean (i+1) at hv
  constructor
  · have hf := A.drift hvu (by linarith)
    have h₇ := mul_nonneg (show 0 ≤ (u-v)/2 by linarith) hp
    linarith only [hf, h₇, he, hv, hr]
  obtain ⟨k,hk⟩ := A.integer_near u
  have hf := A.drift htu (by linarith)
  have h₇ := mul_le_mul_of_nonneg_right (show 1/16 ≤ (u-t)/2 by linarith) hp
  obtain ⟨hl,hh⟩ := abs_le.mp hk
  refine ⟨k,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [he, ht, hf, h₇, hr, hm, hl, hh]

end NoiseCurve
end EntropySlopes
