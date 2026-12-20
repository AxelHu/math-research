import AtomicProfiles.Stages

/-! A finite randomized code with small mean cost and error must have
at least half as many short strings as source points. -/

noncomputable section
namespace AtomicProfiles
open Finset

variable {A W : Type*} [Fintype A] [Fintype W] [DecidableEq A]

def miss (dec : W → A) (w : W → A → ℝ) :=
  ∑ y, ∑ x, if x = dec y then 0 else w y x

def bill (c : W → ℝ) (w : W → A → ℝ) :=
  ∑ y, ∑ x, c y * w y x

lemma message_budget (c : W → ℝ) (w : W → A → ℝ) (dec : W → A)
    (hc : ∀ y, 0 ≤ c y) (hw : ∀ y x, 0 ≤ w y x) {p : ℝ}
    (hs : ∀ x, ∑ y, w y x = p) :
    (Fintype.card A:ℝ) * p ≤ miss dec w + bill c w +
      (#{y | c y < 1} : ℝ) * p := by
  have point (y x) : w y x ≤ (if x = dec y then 0 else w y x) + c y * w y x +
      (if x = dec y then (if c y < 1 then p else 0) else 0) := by
    have hn := mul_nonneg (hc y) (hw y x)
    by_cases h : x = dec y
    · rw [if_pos h, if_pos h, zero_add]
      split
      · have hs' : w y x ≤ p := by
          rw [← hs x]
          exact single_le_sum (f := fun i => w i x) (fun i _ => hw i x) (mem_univ y)
        exact hs'.trans (le_add_of_nonneg_left hn)
      · rw [add_zero]
        exact le_mul_of_one_le_left (hw y x) (le_of_not_gt ‹_›)
    · rw [if_neg h, if_neg h, add_zero]
      exact le_add_of_nonneg_right hn
  have h := sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) (fun x _ => point y x))
  have hl : ∑ y, ∑ x, w y x = (Fintype.card A:ℝ) * p := by
    rw [sum_comm]
    simp only [hs,sum_const,card_univ,nsmul_eq_mul]
  rw [hl] at h
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at h
  have hh : ∑ y, (if c y < 1 then p else 0) = (#{y | c y < 1} : ℝ) * p := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hh] at h
  exact h

/-- Here p is the law of the public design. For each source point x, w
is the joint law of the design and message given x. -/
theorem decoder_bound {D : Type*} [Fintype D]
    (c : W → ℝ) (w : D → W → A → ℝ) (dec : D → W → A)
    (hc : ∀ y, 0 ≤ c y) (hw : ∀ d y x, 0 ≤ w d y x)
    (p : D → ℝ) (hs : ∀ d x, ∑ y, w d y x = p d) (hp : ∑ d, p d = 1)
    (he : ∑ d, miss (dec d) (w d) ≤ (Fintype.card A:ℝ) / 4)
    (hb : ∑ d, bill c (w d) ≤ (Fintype.card A:ℝ) / 4) :
    (Fintype.card A:ℝ) ≤ 2 * (#{y | c y < 1} : ℝ) := by
  have h := sum_le_sum (s := univ) (fun d _ =>
    message_budget c (w d) (dec d) hc (hw d) (hs d))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hp, mul_one, mul_one] at h
  linarith only [he,hb,h]

end AtomicProfiles
