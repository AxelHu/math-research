import FiniteHeightGrids.Compact

/-!
Pooling rows with the same heights preserves the mixture objective.
Every assignment on the pooled rows lifts to an assignment on the
original rows, so the upper cost bound passes to the pooled matrix.
-/

noncomputable section
namespace FiniteHeightGrids

variable {R T I : Type*} [Fintype R] [Fintype T] [DecidableEq T] [Fintype I]
variable {μ : R → ℝ} {h : R → I → ℝ} {p : ℝ} {w : I → ℝ}

def pooled (μ : R → ℝ) (tag : R → T) (u : T) :=
  ∑ r with tag r = u, μ r

omit [Fintype T] in
theorem pooled_nonneg (hμ : ∀ r, 0 ≤ μ r) (tag : R → T) (u : T) :
    0 ≤ pooled μ tag u := Finset.sum_nonneg fun r _ => hμ r

theorem pooled_weight (μ : R → ℝ) (tag : R → T) (f : T → ℝ) :
    ∑ u, pooled μ tag u * f u = ∑ r, μ r * f (tag r) := by
  rw [← Finset.sum_fiberwise Finset.univ tag (fun r => μ r * f (tag r))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pooled,Finset.sum_mul]
  exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]

omit [Fintype I] in
theorem pooled_assign [DecidableEq I] (μ : R → ℝ) (g : T → I → ℝ)
    (tag : R → T) (hg : ∀ r, g (tag r) = h r) (s : T → I) :
    assign (effective (pooled μ tag) g) s = assign (effective μ h) (s ∘ tag) := by
  ext i
  have hh := pooled_weight μ tag (fun u => if s u = i then g u i else 0)
  simpa only [assign,take,effective,Function.comp_apply,hg,mul_ite,mul_zero] using hh

theorem root_scale (hp : 1 < p) (hw : ∀ i, 0 < w i)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) :
    root p w (fun i => t * x i) = t * root p w x := by
  have h : moment p w (fun i => t * x i) = t^p * moment p w x := by
    rw [moment,moment,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.mul_rpow ht (hx i),mul_left_comm]
  have hh : 0 ≤ moment p w x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (hx i) _)
  rw [root,root,h,Real.mul_rpow (Real.rpow_nonneg ht _) hh,
    Real.rpow_rpow_inv ht (zero_lt_one.trans hp).ne']

theorem pooled_objective (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (hμ : ∀ r, 0 ≤ μ r) {g : T → I → ℝ} (hg : ∀ u i, 0 ≤ g u i)
    (tag : R → T) (he : ∀ r, g (tag r) = h r) :
    objective p w (effective (pooled μ tag) g) = objective p w (effective μ h) := by
  calc
    _ = ∑ u, pooled μ tag u * root p w (g u) :=
      Finset.sum_congr rfl fun u _ => root_scale hp hw (hg u) (pooled_nonneg hμ tag u)
    _ = ∑ r, μ r * root p w (g (tag r)) := pooled_weight μ tag (fun u => root p w (g u))
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hh := root_scale hp hw (hg (tag r)) (hμ r)
      rw [he] at hh
      rw [he]
      exact hh.symm

end FiniteHeightGrids
