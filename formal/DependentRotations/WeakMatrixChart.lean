import DependentRotations.WeakMatrix

/-!
# A box chart in every finite-dimensional orthogonal representation

With a basis of size n we use n² coordinates. Bounding both vector norms
by sums of coordinates yields the harmless distance constant n².
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E ι G : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (b : OrthonormalBasis ι ℝ E)

def matrixEntry (x : K) (i : ι × ι) := inner ℝ (b i.1) (ρ x (b i.2))

theorem matrixChart (θ : G → K) : BoxChart
    (fun x y => rotationDist ρ (θ x) (θ y))
    (fun x => matrixEntry ρ b (θ x)) ((Fintype.card ι : ℝ)^2) := by
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · intro x i
    have he := abs_real_inner_le_norm (b i.1) (ρ (θ x) (b i.2))
    rw [LinearIsometryEquiv.norm_map, b.orthonormal.norm_eq_one,
      b.orthonormal.norm_eq_one, one_mul] at he
    exact he
  · intro x y ε hp he
    rw [sq, mul_assoc]
    apply opNorm_of_cols b (by positivity)
    intro j
    apply norm_of_entry_bounds b
    intro i
    change |inner ℝ (b i) (ρ (θ x) (b j) - ρ (θ y) (b j))| ≤ _
    rw [inner_sub_right]
    exact he (i,j)

variable [TopologicalSpace G]

include b in
theorem continuous_rotationOp {θ : G → K}
    (h : ∀ y, Continuous fun g => ρ (θ g) y) :
    Continuous fun g => rotationOp ρ (θ g) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  let s (g : G) := ∑ i, ‖ρ (θ g) (b i) - ρ (θ x) (b i)‖
  have hs : Continuous s :=
    continuous_finset_sum _ (fun i _ => ((h (b i)).sub continuous_const).norm)
  have hx : (Fintype.card ι : ℝ) * s x = 0 := by simp [s]
  have ht := (continuous_const (y := (Fintype.card ι : ℝ))).mul hs
  have huv : Filter.Tendsto (fun g => (Fintype.card ι : ℝ) * s g)
      (nhds x) (nhds ((Fintype.card ι : ℝ) * s x)) := ht.continuousAt
  rw [hx] at huv
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ huv
  intro g
  apply opNorm_of_cols b
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  intro i
  exact Finset.single_le_sum (f := fun j => ‖ρ (θ g) (b j) - ρ (θ x) (b j)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

end DependentRotations.Mixing
