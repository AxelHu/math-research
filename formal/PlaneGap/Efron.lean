import PlaneGap.Resample

/-! Efron--Stein via partial coordinate exchange, with a separate
coordinate-blind comparison function for each coordinate. -/

noncomputable section

namespace PlaneGap

open Finset

variable {I A : Type*} [DecidableEq I] [Fintype I] [Fintype A]

theorem corr_step (d : I → Law A) (f : (I → A) → ℝ) (s : Finset I)
    (i : I) (hi : i ∉ s) :
    2 * (corr d f s - corr d f (insert i s)) ≤ changeSq d f {i} := by
  have he (x y : I → A) :
      mix {i} (mix s x y) (mix s y x) = mix (insert i s) x y := by
    funext j
    by_cases h : j = i
    · subst j
      simp [mix, hi]
    · simp [mix, h]
  have h1 := exchange d {i} (fun z => f z.1 * f (mix s z.1 z.2))
  have h2 := exchange d {i} (fun z => f z.1 * f (mix (insert i s) z.1 z.2))
  have h3 := exchange d s (fun z => (f z.1 - f (mix {i} z.1 z.2)) ^ 2)
  simp only [swap, mix_other hi, mix_insert hi, he] at h1 h2 h3
  have step (z : (I → A) × (I → A)) :
      2 * (f z.1 * f (mix s z.1 z.2) - f z.1 * f (mix (insert i s) z.1 z.2) -
        f (mix {i} z.1 z.2) * f (mix s z.1 z.2) +
        f (mix {i} z.1 z.2) * f (mix (insert i s) z.1 z.2)) ≤
      (f z.1 - f (mix {i} z.1 z.2)) ^ 2 +
        (f (mix s z.1 z.2) - f (mix (insert i s) z.1 z.2)) ^ 2 := by
    linarith [sq_nonneg (f z.1 - f (mix {i} z.1 z.2) -
        (f (mix s z.1 z.2) - f (mix (insert i s) z.1 z.2)))]
  have h := ((Law.joint d).pair (Law.joint d)).avg_mono step
  simp only [Law.avg_mul, Law.avg_add, Law.avg_sub] at h
  unfold corr changeSq
  linarith

def Law.variance {A : Type*} [Fintype A] (P : Law A) (f : A → ℝ) : ℝ :=
  P.avg (fun x => f x ^ 2) - (P.avg f) ^ 2

theorem efron_stein (d : I → Law A) (f : (I → A) → ℝ) (g : I → (I → A) → ℝ)
    (hg : ∀ i x y, g i (mix {i} x y) = g i x) :
    (Law.joint d).variance f ≤
      ∑ i, (Law.joint d).avg (fun x => (f x - g i x) ^ 2) := by
  have h (s : Finset I) :
      (Law.joint d).avg (fun x => f x ^ 2) - corr d f s ≤
        ∑ i ∈ s, (Law.joint d).avg (fun x => (f x - g i x) ^ 2) := by
    induction s using Finset.induction_on with
    | empty =>
      have hm (x y : I → A) : mix ∅ x y = x := by
        funext i
        simp [mix]
      simp only [corr_square, hm, Law.avg_const, sub_self, sum_empty, le_refl]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      linarith [corr_step d f s i hi, changeSq_le d f (g i) {i} (hg i)]
  have hm (x y : I → A) : mix univ x y = y := by
    funext i
    simp [mix]
  simpa only [Law.variance, corr_square, hm, Law.avg_const] using h univ

end PlaneGap
