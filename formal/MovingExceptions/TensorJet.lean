import MovingExceptions.AnalyticRank
import MovingExceptions.TensorPlane
import MovingExceptions.Jet

/-! Rectangular systems. After retaining a coordinate slice at the
source, an arbitrary choice of the surviving pivot coordinates costs
at most the product of the largest remaining dimensions. -/
namespace MovingExceptions
open Module Submodule

theorem tensorLoss_le {N M : ℕ → ℕ} {r : ℕ} (h : ∀ i < r, N i ≤ M i) (w : ℕ) :
    tensorLoss N r w ≤ tensorLoss M r w := by
  rw [tensorLoss_factor,tensorLoss_factor]
  apply Nat.mul_le_mul
  · apply Nat.sub_le_sub_right
    exact Finset.prod_le_prod' fun i hi => h i (Finset.mem_Ico.mp hi).2
  · exact Finset.prod_le_prod' fun i hi => h i
      (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le _ _))

variable {K E W : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [Module ℝ E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {r : ℕ} {M : ℕ → ℕ}

theorem tensor_jet (hs : Antitone M) (hm : ∀ i, 2 ≤ M i)
    (g : ∀ i : Fin r, Fin (M i.val) → ℝ → ℝ)
    (hi : ∀ i, LinearIndependent ℝ (g i))
    (ha : ∀ i j, AnalyticOnNhd ℝ (g i j) Set.univ)
    (P : Submodule ℝ W) (e : P ≃ₗ[ℝ] tensorSpace g)
    (φ : analyticRing (Set.univ : Set (Fin r → ℝ)) →+* K)
    (hφ : Function.Injective φ) (D : W →ₗ[ℝ] E) (T : (Fin r → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (analyticGradient φ (e x).val
      (tensor_analytic g ha _ (e x).property)))
    (A : Submodule K E) (Z : Submodule ℝ W) (hz : ∀ x ∈ Z, D x ∈ A) :
    tensorLoss M r (finrank K T.range - finrank K A) + finrank ℝ Z ≤ finrank ℝ W := by
  let f := (tensorSpace g).subtype.comp e.toLinearMap
  have hf : Function.Injective f := (tensorSpace g).subtype_injective.comp e.injective
  let V := (Z.comap P.subtype).map f
  have hv : V ≤ tensorSpace g := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    exact (e x).property
  have hpa : ∀ p ∈ (V : Set _), AnalyticOnNhd ℝ p Set.univ :=
    fun _ hp => tensor_analytic g ha _ (hv hp)
  have hgrad (p) (hp : p ∈ (V : Set _)) :
      analyticGradient φ p (hpa p hp) ∈ A.comap T := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    rw [mem_comap]
    exact (chain x) ▸ hz x.val hx
  have hsize : tensorSize M r ≤ finrank ℝ P := by
    rw [e.finrank_eq,tensor_dimension g hi]
    exact le_of_eq (Fin.prod_univ_eq_prod_range M r).symm
  obtain ⟨q,a,c,hq,hc⟩ := tensor_plane_bound g ha V hv
  have hr := analytic_rank φ hφ V hpa (A.comap T) hgrad a
  have hq' : q ≤ r - (finrank K T.range - finrank K A) := by
    rw [hq]
    simpa using hr.trans (preimage_dimension T A)
  exact slice_loss P Z f hf hsize (hc.trans ((chosen_product_le hs c).trans
    (tensorSize_mono hm hq')))

end MovingExceptions
