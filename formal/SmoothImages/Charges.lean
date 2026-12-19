import SmoothImages.Tensor
import SmoothImages.Resampling

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {p : ι → ℝ} {t L : ℝ}

/-- The entire conditional entropy on one fiber is charged to positive changes. -/
theorem fiber_charge (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (X : ι → ℝ) (ht : |t| ≤ L) :
    functional p (fun i => exp (t * X i)) ≤
      t ^ 2 * av p (fun i => exp (t * X i) * av p (fun j => upward L (X i) (X j))) := by
  let W (i : ι) := exp (t * X i)
  let F (i j : ι) := W i * upward L (X i) (X j)
  have h₁ := functional_pair hp hs (W := W) (fun _ => exp_pos _)
  have h₂ :
      av p (fun i => av p (fun j => (W j - W i) * (log (W j) - log (W i)))) ≤
        av p (fun i => av p (fun j => t ^ 2 * (F i j + F j i))) :=
    av_le hp fun i => av_le hp fun j => step _ _ _ _ ht
  have h₃ := h₁.trans h₂
  simp only [mul_av, av_add] at h₃
  rw [independent_swap p F] at h₃
  have h₄ : av p (fun i => av p (F i)) =
      av p (fun i => exp (t * X i) * av p (fun j => upward L (X i) (X j))) := by
    simp only [F, W, mul_av]
  rw [h₄] at h₃
  linarith

variable {n : ℕ}

/-- Exponential moment of the upward change at a word after resampling index k. -/
def charge (p : ι → ℝ) (X : (Fin n → ι) → ℝ) (L : ℝ) (k : Fin n)
    (x : Fin n → ι) : ℝ := av p fun b => upward L (X x) (X (Function.update x k b))

theorem risk_bound (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (X : (Fin n → ι) → ℝ) (k : Fin n) (ht : |t| ≤ L) :
    risk p (fun x => exp (t * X x)) k ≤
      t ^ 2 * av (productWeight p n) (fun x => exp (t * X x) * charge p X L k x) := by
  rw [risk, ← refresh hs n k (fun x => exp (t * X x) * charge p X L k x), ← mul_av]
  apply av_le (productWeight_pos hp n)
  intro x
  have h := fiber_charge hp hs (fun b => X (Function.update x k b)) ht
  simpa only [charge, Function.update_idem] using h

theorem tensor_charge (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (X : (Fin n → ι) → ℝ) (ht : |t| ≤ L) :
    functional (productWeight p n) (fun x => exp (t * X x)) ≤
      t ^ 2 * av (productWeight p n) (fun x => exp (t * X x) * ∑ k, charge p X L k x) := by
  have h := tensorize hp hs n (fun x => exp (t * X x)) (fun _ => exp_pos _)
  refine h.trans ?_
  simp only [Finset.mul_sum, av_sum]
  exact Finset.sum_le_sum fun k _ => risk_bound hp hs X k ht

end SmoothImages
