import SharpChain.Mesh
import Mathlib.Data.Real.Sqrt

noncomputable section

namespace SharpChain

namespace Mesh

variable (L : Mesh)

theorem congr {f g : ℝ → ℝ} (h : ∀ t ∈ L.points, f t = g t) :
    L.total f = L.total g :=
  Finset.sum_congr rfl fun t ht => congrArg (L.width t * ·) (h t ht)

theorem mono {f g : ℝ → ℝ} (h : ∀ t ∈ L.points, f t ≤ g t) :
    L.total f ≤ L.total g :=
  Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (L.positive t ht)

theorem nonneg {f : ℝ → ℝ} (h : ∀ t ∈ L.points, 0 ≤ f t) : 0 ≤ L.total f :=
  Finset.sum_nonneg fun t ht => mul_nonneg (L.positive t ht) (h t ht)

theorem add (f g : ℝ → ℝ) :
    L.total (fun t => f t + g t) = L.total f + L.total g := by
  simp only [total, mul_add, Finset.sum_add_distrib]

theorem sub (f g : ℝ → ℝ) :
    L.total (fun t => f t - g t) = L.total f - L.total g := by
  simp only [total, mul_sub, Finset.sum_sub_distrib]

theorem scale (c : ℝ) (f : ℝ → ℝ) : L.total (fun t => c * f t) = c * L.total f := by
  unfold total
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem scaleRight (c : ℝ) (f : ℝ → ℝ) :
    L.total (fun t => f t * c) = L.total f * c := by
  simp only [total, Finset.sum_mul, mul_assoc]

theorem swap (D : Mesh) (f : ℝ → ℝ → ℝ) :
    L.total (fun t => D.total (f t)) = D.total (fun u => L.total (fun t => f t u)) := by
  simp only [total, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem sum {α : Type*} (s : Finset α) (f : ℝ → α → ℝ) :
    L.total (fun t => ∑ x ∈ s, f t x) = ∑ x ∈ s, L.total (fun t => f t x) := by
  simp only [total, Finset.mul_sum]
  exact Finset.sum_comm

theorem tensor (f g : ℝ → ℝ) :
    L.total (fun a => L.total (fun b => f a * g b)) = L.total f * L.total g := by
  simp only [L.scale, L.scaleRight]

theorem cauchy (f g : ℝ → ℝ) :
    L.total (fun t => f t * g t) ≤
      Real.sqrt (L.total (fun t => f t * f t)) * Real.sqrt (L.total (fun t => g t * g t)) := by
  let u := fun t => Real.sqrt (L.width t) * f t
  let v := fun t => Real.sqrt (L.width t) * g t
  have h (j k : ℝ → ℝ) : (∑ t ∈ L.points, (Real.sqrt (L.width t) * j t) *
      (Real.sqrt (L.width t) * k t)) = L.total (fun t => j t * k t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (L.positive t ht)]
  have H := Finset.sum_mul_sq_le_sq_mul_sq L.points u v
  unfold u v at H
  simp only [pow_two, h] at H
  have hf := L.nonneg (f := fun t => f t * f t) fun t _ => mul_self_nonneg _
  have hg := L.nonneg (f := fun t => g t * g t) fun t _ => mul_self_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hg, pow_two]
  exact H

end Mesh

end SharpChain
