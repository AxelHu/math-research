import MultiplicativeConvolutions.FairCoinFourier
import MultiplicativeConvolutions.BernoulliPrefixLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Transfer the finite fair-coin product bound to the genuine
infinite spare-translation law. Absolute summability gives pointwise
convergence and the complex phase is bounded by one, so no extra
Fourier regularity assumption is needed. -/
noncomputable section
namespace MultiplicativeConvolutions.InfiniteSparseFourier
open Set Filter Topology MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.BernoulliPrefixLaw

def sparseSeries (a : ℕ→ℝ) (x : ℕ→Fin 2) : ℝ := ∑' i,coin (a i) (x i)

def infiniteFourier (a : ℕ→ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℕ→Fin 2,phase (ξ*sparseSeries a x) ∂law fair

def partialPhase (a : ℕ→ℝ) (ξ : ℝ) (n : ℕ) (x : ℕ→Fin 2) : ℂ :=
  phase (ξ*(∑ i∈Finset.range n,coin (a i) (x i)))

theorem phase_continuous : Continuous phase := by
  unfold phase
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem partialPhase_measurable (a : ℕ→ℝ) (ξ : ℝ) (n : ℕ) :
    Measurable (partialPhase a ξ n) := by
  unfold partialPhase
  refine phase_continuous.measurable.comp (measurable_const.mul ?_)
  exact Finset.measurable_sum _ fun i _=>(measurable_of_countable (coin (a i))).comp (measurable_pi_apply i)

theorem partialFourier_norm_eq (a : ℕ→ℝ) (ξ : ℝ) (n : ℕ) :
    ‖∫ x,partialPhase a ξ n x ∂law fair‖=
      ∏ i∈Finset.range n,|Real.cos (Real.pi*(ξ*a i))| := by
  let R := Finset.range n
  let F (x : (i : R)→Fin 2) := phase (ξ*(∑ i : R,coin (a i) (x i)))
  have hFm : Measurable F := measurable_of_countable _
  have h := integral_map (μ:=law fair) (f:=F) (Finset.measurable_restrict R).aemeasurable hFm.aestronglyMeasurable
  have hMap : (law fair).map R.restrict=Measure.pi (fun _ : R=>fair) :=
    infinitePi_map_restrict (fun _ : ℕ=>fair)
  rw [hMap] at h
  have he (x : ℕ→Fin 2) : F (R.restrict x)=partialPhase a ξ n x := by
    unfold F partialPhase
    rw [←Finset.sum_coe_sort R (fun i=>coin (a i) (x i))]
    rfl
  simp_rw [he] at h
  calc
    _ = ‖finiteFourier (I:=R) (fun i=>a i) ξ‖ := congrArg norm h.symm
    _ = _ := (finiteFourier_norm (I:=R) (fun i=>a i) ξ).trans (Finset.prod_coe_sort R (fun i=> |Real.cos (Real.pi*(ξ*a i))|))

theorem infiniteFourier_tendsto (a : ℕ→ℝ) (ha : Summable (fun i=>|a i|)) (ξ : ℝ) :
    Tendsto (fun n=>∫ x,partialPhase a ξ n x ∂law fair) atTop (𝓝 (infiniteFourier a ξ)) := by
  unfold infiniteFourier
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>(partialPhase_measurable a ξ n).aestronglyMeasurable) (integrable_const _)
  · intro n
    exact ae_of_all _ fun x=>by rw [partialPhase,phase_norm]
  · apply ae_of_all
    intro x
    have hS : Summable (fun i=>coin (a i) (x i)) := Summable.of_norm_bounded ha fun i=>by
      by_cases h : x i=0
      · simp [coin,h]
      · simp [coin,h,Real.norm_eq_abs]
    have HT := hS.hasSum.tendsto_sum_nat
    exact (phase_continuous.tendsto _).comp (HT.const_mul ξ)

theorem infinite_selected_cosine_factors (a : ℕ→ℝ) (ha : Summable (fun i=>|a i|))
    (ξ : ℝ) (J : Finset ℕ) :
    ‖infiniteFourier a ξ‖≤∏ i∈J,|Real.cos (Real.pi*(ξ*a i))| := by
  apply le_of_tendsto ((infiniteFourier_tendsto a ha ξ).norm)
  refine eventually_atTop.mpr ⟨J.sup id+1,fun n hn=>?_⟩
  rw [partialFourier_norm_eq]
  have hJR : J⊆Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)).trans_le hn)
  exact Finset.prod_le_prod_of_subset_of_le_one hJR
    (fun i _=>abs_nonneg _) (fun i _ _=>Real.abs_cos_le_one _)

end MultiplicativeConvolutions.InfiniteSparseFourier
