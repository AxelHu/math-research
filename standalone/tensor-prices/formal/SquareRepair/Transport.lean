module
public import SquareRepair.Assignment
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Removing a common background in finite quadratic transport

The edge family and the requested source and target lists have the same
signed difference. If the incoming mass is dominated by K times the two
lists combined, the least cost of directly matching them is at most
84 K times the cost of the edge family. The ambient pseudometric space
can be infinite.
-/

namespace PhasePrices.SquareRepair

noncomputable section

open Finset

variable {X I E : Type*} [PseudoMetricSpace X] [Fintype I] [Fintype E]

/-- Two scalar functions on the whole space extending an assignment
certificate on a paired list. -/
theorem envelope [Nonempty I] (x y : I → X) (u v : I → ℝ)
    (hu : ∀ i j, u i + v j ≤ dist (x i) (y j) ^ 2)
    (hv : ∀ i, u i + v i = dist (x i) (y i) ^ 2) :
    ∃ F r : X → ℝ, (∀ i, dist (x i) (y i) ^ 2 ≤ F (x i) - F (y i)) ∧
      (∀ i, r (x i) ^ 2 + r (y i) ^ 2 ≤ 5 * dist (x i) (y i) ^ 2) ∧
      (∀ z w, F z - F w ≤ 2 * dist z w ^ 2 + 4 * dist z w * r w) := by
  classical
  have hm (z : X) : ∃ i, ∀ j, 2 * dist z (y i) ^ 2 - v i ≤
      2 * dist z (y j) ^ 2 - v j := by
    obtain ⟨i, _, hi⟩ := univ.exists_min_image
      (fun i => 2 * dist z (y i) ^ 2 - v i) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose p hp using hm
  refine ⟨fun z => 2 * dist z (y (p z)) ^ 2 - v (p z), fun z => dist z (y (p z)),
    ?_, ?_, ?_⟩
  · intro i
    have h := hp (y i) i
    rw [dist_self] at h
    linarith only [hu i (p (x i)), hv i, h, sq_nonneg (dist (x i) (y (p (x i))))]
  · intro i
    have hx : dist (x i) (y (p (x i))) ^ 2 ≤ dist (x i) (y i) ^ 2 := by
      linarith only [hu i (p (x i)), hp (x i) i, hv i]
    have h := hp (y i) i
    rw [dist_self] at h
    have ht := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
      (dist_triangle (x i) (y i) (y (p (y i))))
    have hy : dist (y i) (y (p (y i))) ^ 2 ≤ 4 * dist (x i) (y i) ^ 2 := by
      nlinarith only [hu i (p (y i)), h, hv i, ht,
        sq_nonneg (dist (y i) (y (p (y i))) - 2 * dist (x i) (y i))]
    linarith only [hx, hy]
  · intro z w
    have ht := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
      (dist_triangle z w (y (p w)))
    nlinarith only [hp z (p w), ht]

omit [PseudoMetricSpace X] in
lemma edge_inequality {F G x r K : ℝ} (hK : 1 ≤ K)
    (h : F - G ≤ 2 * x ^ 2 + 4 * x * r) :
    10 * K * (F - G) ≤ 420 * K ^ 2 * x ^ 2 + r ^ 2 := by
  have hK' : 0 ≤ K := by linarith
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 10 * K by positivity)
  have hkx : 0 ≤ K * (K - 1) * x ^ 2 :=
    mul_nonneg (mul_nonneg hK' (by linarith)) (sq_nonneg _)
  nlinarith only [he, hkx, sq_nonneg (20 * K * x - r)]

theorem rematch_paired (x y : I → X) (s t : E → X) {K : ℝ} (hK : 1 ≤ K)
    (hnet : ∀ f : X → ℝ, (∑ i, (f (x i) - f (y i))) = ∑ e, (f (s e) - f (t e)))
    (hcap : ∀ f : X → ℝ, (∀ z, 0 ≤ f z) →
      (∑ e, f (t e)) ≤ K * ∑ i, (f (x i) + f (y i)))
    (F r : X → ℝ) (hf : ∀ i, dist (x i) (y i) ^ 2 ≤ F (x i) - F (y i))
    (hr : ∀ i, r (x i) ^ 2 + r (y i) ^ 2 ≤ 5 * dist (x i) (y i) ^ 2)
    (he : ∀ z w, F z - F w ≤ 2 * dist z w ^ 2 + 4 * dist z w * r w) :
    (∑ i, dist (x i) (y i) ^ 2) ≤ 84 * K * ∑ e, dist (s e) (t e) ^ 2 := by
  have hK' : 0 < K := by linarith
  have h₁ := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [hnet] at h₁
  have h₂ := sum_le_sum (s := univ) (fun e _ => edge_inequality hK (he (s e) (t e)))
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h₂
  have h₃ := hcap (fun z => r z ^ 2) (fun _ => sq_nonneg _)
  have h₄ := sum_le_sum (s := univ) (fun i _ => hr i)
  rw [← mul_sum] at h₄
  apply (mul_le_mul_iff_right₀ hK').mp
  nlinarith only [h₂, h₃, mul_le_mul_of_nonneg_left h₁ hK'.le,
    mul_le_mul_of_nonneg_left h₄ hK'.le]

/-- A uniform bound with no dependence on the number of points. -/
theorem rematch (x y : I → X) (s t : E → X) {K : ℝ} (hK : 1 ≤ K)
    (hnet : ∀ f : X → ℝ, (∑ i, (f (x i) - f (y i))) = ∑ e, (f (s e) - f (t e)))
    (hcap : ∀ f : X → ℝ, (∀ z, 0 ≤ f z) →
      (∑ e, f (t e)) ≤ K * ∑ i, (f (x i) + f (y i))) :
    ∃ σ : Equiv.Perm I,
      (∑ i, dist (x i) (y (σ i)) ^ 2) ≤ 84 * K * ∑ e, dist (s e) (t e) ^ 2 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨Equiv.refl _, ?_⟩
    rw [Fintype.sum_empty]
    have hk : 0 ≤ K := by linarith
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  | inr h =>
    obtain ⟨σ, u, v, hu, hv⟩ := assignment (fun i j => dist (x i) (y j) ^ 2)
    obtain ⟨F, r, hf, hr, he⟩ := envelope x (fun i => y (σ i)) u v hu hv
    refine ⟨σ, rematch_paired x (fun i => y (σ i)) s t hK ?_ ?_ F r hf hr he⟩
    · intro f
      rw [← hnet, sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp σ (fun i => f (y i))]
    · intro f h₀
      rw [sum_add_distrib, Equiv.sum_comp σ (fun i => f (y i)), ← sum_add_distrib]
      exact hcap f h₀

end

end PhasePrices.SquareRepair
