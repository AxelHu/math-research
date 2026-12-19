import MovingExceptions.Gradient

/-! Restriction to a coordinate plane of the maximum rank is faithful
on an analytic linear system. -/
namespace MovingExceptions

open Module Submodule Filter Topology

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {q : ℕ}

noncomputable def axis (c : Fin q ↪ σ) : (Fin q → ℝ) →ₗ[ℝ] (σ → ℝ) :=
  Fintype.linearCombination ℝ fun i => Pi.single (c i) 1

omit [Fintype σ] in
theorem axis_selected (c : Fin q ↪ σ) (v : Fin q → ℝ) (i : Fin q) :
    axis c v (c i) = v i := by
  simp [axis,Fintype.linearCombination_apply,Finset.sum_apply,Pi.single_apply]

omit [Fintype σ] in
theorem axis_fixed (c : Fin q ↪ σ) (v : Fin q → ℝ) {j : σ} (hj : j ∉ Set.range c) :
    axis c v j = 0 := by
  have h (i) : j ≠ c i := fun he => hj ⟨i,he.symm⟩
  simp [axis,Fintype.linearCombination_apply,Finset.sum_apply,h]

omit [DecidableEq σ] in
theorem pivot_basis (v : Fin q → σ → ℝ) (hi : LinearIndependent ℝ v) :
    ∃ c : Fin q ↪ σ, LinearIndependent ℝ (fun i j => v i (c j)) := by
  let W := span ℝ (Set.range v)
  have hc : Fintype.card (Fin q) = finrank ℝ W := linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨c,hc⟩ := coordinate_pivots W
  refine ⟨e.toEmbedding.trans c,hi.map_injOn (restrictCoords ℝ (c ∘ e)) ?_⟩
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply hc _ (W.sub_mem hx hy)
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact sub_eq_zero.mpr (congrFun hxy i)

theorem right_section (f : Fin q → (σ → ℝ) → ℝ) (a : σ → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) a)
    (hi : LinearIndependent ℝ (fun i => gradientRow (f i) a)) :
    ∃ (c : Fin q ↪ σ) (T : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ)),
      ∀ y, fderiv ℝ (fun x i => f i x) a (axis c (T y)) = y := by
  obtain ⟨c,hc⟩ := pivot_basis _ hi
  let M : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j => gradientRow (f i) a (c j)
  have hM : Function.Surjective M.mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.linearIndependent_rows_iff_isUnit.mp hc)
  obtain ⟨T,hT⟩ := M.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hM)
  refine ⟨c,T,fun y => ?_⟩
  have ht : M.mulVec (T y) = y := LinearMap.congr_fun hT y
  rw [fderiv_pi hf]
  funext i
  change fderiv ℝ (f i) a (axis c (T y)) = y i
  apply Eq.trans _ (congrFun ht i)
  simp [M,axis,Fintype.linearCombination_apply,map_sum,Matrix.mulVec,dotProduct,
    gradientRow,mul_comm]

theorem faithful_plane (A : Set ((σ → ℝ) → ℝ))
    (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ) :
    ∃ (q : ℕ) (a : σ → ℝ) (c : Fin q ↪ σ),
      q = finrank ℝ (gradientSpace A a) ∧
      ∀ g ∈ A, (∀ t, g (a + axis c t) = 0) → g = 0 := by
  obtain ⟨a,hmax⟩ := maximum_gradient A
  let q := finrank ℝ (gradientSpace A a)
  obtain ⟨f,hf,hi⟩ := gradient_basis A a
  have han i := ha (f i) (hf i)
  obtain ⟨c,T,ht⟩ := right_section f a (fun i => (han i a trivial).differentiableAt) hi
  refine ⟨q,a,c,rfl,fun g hg hz => ?_⟩
  apply slice_zero (fun x i => f i x) g a (AnalyticOnNhd.pi han)
    (ha g hg) (LinearMap.toContinuousLinearMap ((axis c).comp T)) ht
  · filter_upwards [gradient_open f a han hi] with x hx
    exact gradient_kernel A f x hf (fun i => (han i x trivial).differentiableAt)
      hx (hmax x) g hg
  · exact fun y => hz (T y)

end MovingExceptions
