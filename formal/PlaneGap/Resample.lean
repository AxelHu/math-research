import PlaneGap.Exchange

/-! Exact conditional square control for replacing a coordinate. -/

noncomputable section

namespace PlaneGap

open Finset

variable {I A : Type*} [DecidableEq I] [Fintype I] [Fintype A]

def corr (d : I → Law A) (f : (I → A) → ℝ) (s : Finset I) : ℝ :=
  ((Law.joint d).pair (Law.joint d)).avg (fun z => f z.1 * f (mix s z.1 z.2))

theorem corr_square (d : I → Law A) (f : (I → A) → ℝ) (s : Finset I) :
    corr d f s = (Law.joint d).avg
      (fun x => ((Law.joint d).avg (fun y => f (mix s x y))) ^ 2) := by
  let g (x : I → A) := (Law.joint d).avg (fun y => f (mix s x y))
  have hg (x y) : g (mix s x y) = g x := by
    have hmix (u : I → A) : mix s (mix s x y) u = mix s x u := by
      funext i
      by_cases hi : i ∈ s <;> simp [mix,hi]
    unfold g
    simp only [hmix]
  have h := exchange d s (fun z => f z.1 * g z.1)
  simp only [swap, hg, Law.avg_pair, Law.avg_mul_right, Law.avg_const] at h
  rw [corr, Law.avg_pair]
  simp only [Law.avg_mul]
  change (Law.joint d).avg (fun x => f x * g x) =
    (Law.joint d).avg (fun x => g x ^ 2)
  simpa only [sq] using h.symm

theorem corr_nonneg (d : I → Law A) (f : (I → A) → ℝ) (s : Finset I) :
    0 ≤ corr d f s := by
  rw [corr_square]
  apply Law.avg_nonneg
  intro x
  exact sq_nonneg _

def changeSq (d : I → Law A) (f : (I → A) → ℝ) (s : Finset I) : ℝ :=
  ((Law.joint d).pair (Law.joint d)).avg
    (fun z => (f z.1 - f (mix s z.1 z.2)) ^ 2)

theorem changeSq_eq (d : I → Law A) (f : (I → A) → ℝ) (s : Finset I) :
    changeSq d f s = 2 * ((Law.joint d).avg (fun x => f x ^ 2) - corr d f s) := by
  have hm := exchange d s (fun z => f z.1 ^ 2)
  simp only [swap] at hm
  have hpoint (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2 * (x*y) := by ring
  unfold changeSq corr
  simp only [hpoint, Law.avg_sub, Law.avg_add, Law.avg_mul]
  rw [hm]
  have he : ((Law.joint d).pair (Law.joint d)).avg (fun z => f z.1 ^ 2) =
      (Law.joint d).avg (fun x => f x ^ 2) := by
    rw [Law.avg_pair]
    simp only [Law.avg_const]
  rw [he]
  ring

theorem changeSq_le (d : I → Law A) (f g : (I → A) → ℝ) (s : Finset I)
    (hg : ∀ x y, g (mix s x y) = g x) :
    changeSq d f s ≤ 2 * (Law.joint d).avg (fun x => (f x - g x) ^ 2) := by
  have he : changeSq d f s = changeSq d (fun x => f x - g x) s := by
    unfold changeSq
    congr 1
    funext z
    dsimp only
    rw [hg]
    ring
  rw [he, changeSq_eq]
  linarith [corr_nonneg d (fun x => f x - g x) s]

end PlaneGap
