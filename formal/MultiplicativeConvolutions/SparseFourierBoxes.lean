import MultiplicativeConvolutions.SparseExceptionalAllArms

/-! The actual multivariate sparse-coin Fourier transform factors
over independent arms. Above a threshold all its coordinates lie in
the corresponding one-dimensional large spectrum, giving a short
box cover in the ambient maximum norm. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseFourierBoxes
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.InfiniteSparseFourier

variable {I : Type*} [Fintype I]

def productSparseFourier (a : I→ℕ→ℝ) (ξ : I→ℝ) : ℂ :=
  ∫ x : I→ℕ→Fin 2, phase (∑ i,ξ i*sparseSeries (a i) (x i)) ∂(Measure.pi (fun _=>law fair))

theorem productSparseFourier_factor (a : I→ℕ→ℝ) (ξ : I→ℝ) :
    productSparseFourier a ξ=∏ i,infiniteFourier (a i) (ξ i) := by
  unfold productSparseFourier infiniteFourier
  simp only [phase_sum]
  exact integral_fintype_prod_eq_prod (μ:=fun _ : I=>law fair)
    (fun i x=>phase (ξ i*sparseSeries (a i) x))

theorem productSparseFourier_le_coordinate (a : I→ℕ→ℝ)
    (ha : ∀ i,Summable (fun j=>|a i j|)) (ξ : I→ℝ) (i : I) :
    ‖productSparseFourier a ξ‖≤‖infiniteFourier (a i) (ξ i)‖ := by
  classical
  rw [productSparseFourier_factor,norm_prod,←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact Finset.prod_le_one (fun j _=>norm_nonneg _) (fun j _=>by
    simpa using infinite_selected_cosine_factors (a j) (ha j) (ξ j) ∅)

theorem product_sparse_boxes (a : I→ℕ→ℝ) (ha : ∀ i,Summable (fun j=>|a i j|))
    (S : I→Finset ℝ) {M T N : ℝ}
    (hCount : ∀ i,(S i).card≤N)
    (hCover : ∀ i t,|t|≤M → T<‖infiniteFourier (a i) t‖ → ∃ y∈S i,t∈Set.Icc y (y+1)) :
    ∃ C : Finset (I→ℝ),(C.card:ℝ)≤N^(Fintype.card I) ∧
      ∀ ξ : I→ℝ,‖ξ‖≤M → T<‖productSparseFourier a ξ‖ →
        ∃ c∈C,‖ξ-c‖≤1 := by
  classical
  let C := Fintype.piFinset S
  refine ⟨C,?_ ,?_⟩
  · rw [Fintype.card_piFinset,Nat.cast_prod]
    calc
      _ ≤ ∏ _i : I,N := Finset.prod_le_prod (fun _ _=>by positivity) (fun i _=>hCount i)
      _ = _ := by simp
  · intro ξ hξ hF
    have H (i : I) : ∃ y∈S i,ξ i∈Set.Icc y (y+1) :=
      hCover i (ξ i) ((norm_le_pi_norm ξ i).trans hξ)
        (hF.trans_le (productSparseFourier_le_coordinate a ha ξ i))
    choose c hc hD using H
    refine ⟨c,Fintype.mem_piFinset.mpr hc,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_⟩
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    have Hd := hD i
    exact ⟨by linarith only [Hd.1],by linarith only [Hd.2]⟩

end MultiplicativeConvolutions.SparseFourierBoxes
