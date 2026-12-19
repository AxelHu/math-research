import MultiplicativeConvolutions.BandLpInterpolation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The L¹ and Lᵖ limits of a telescoping family are the same function. No finite-volume embedding is used. -/
noncomputable section
namespace MultiplicativeConvolutions.CommonLpBandLimit
open Filter MeasureTheory Topology
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem sequence_limit {p : ℝ≥0∞} [Fact (1≤p)] (f : ℕ→X→ℝ) (hf : ∀ n,MemLp (f n) p ν)
    (hs : Summable fun n=>(eLpNorm (f (n+1)-f n) p ν).toReal) :
    ∃ g : Lp ℝ p ν,Tendsto (fun n=>(hf n).toLp (f n)) atTop (𝓝 g) ∧ TendstoInMeasure ν f atTop g := by
  let F (n : ℕ):= (hf n).toLp (f n)
  have he (n : ℕ) : dist (F n) (F (n+1))=(eLpNorm (f (n+1)-f n) p ν).toReal := by
    rw [dist_comm,Lp.dist_edist,Lp.edist_toLp_toLp]
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (fun n=>(he n).le) hs)
  exact ⟨g,hg,(tendstoInMeasure_of_tendsto_Lp hg).congr_left (fun n=>(hf n).coeFn_toLp)⟩

theorem compatible_limit {p : ℝ≥0∞} (hp : 1≤p) (f : ℕ→X→ℝ) (hf : ∀ n,Integrable (f n) ν)
    (hf' : ∀ n,MemLp (f n) p ν) (h₁ : Summable fun n=>∫ x, ‖f (n+1) x-f n x‖ ∂ν)
    (hp' : Summable fun n=>(eLpNorm (f (n+1)-f n) p ν).toReal) :
    ∃ g : Lp ℝ 1 ν, MemLp (fun x=>g x) p ν ∧
      Tendsto (fun n=>(hf n).toL1 (f n)) atTop (𝓝 g) := by
  letI : Fact (1≤p):=⟨hp⟩
  have he (n : ℕ) : (eLpNorm (f (n+1)-f n) 1 ν).toReal=(∫ x, ‖f (n+1) x-f n x‖ ∂ν) := by
    rw [eLpNorm_one_eq_lintegral_enorm,←ofReal_integral_norm_eq_lintegral_enorm ((hf (n+1)).sub (hf n)),ENNReal.toReal_ofReal]
    all_goals first | rfl | exact integral_nonneg (fun x=>norm_nonneg ((f (n+1)-f n) x))
  obtain ⟨g,hg,hm⟩:= sequence_limit (p:=1) f (fun n=>memLp_one_iff_integrable.2 (hf n)) (by simpa only [he] using h₁)
  obtain ⟨g',_,hm'⟩:=sequence_limit (p:=p) f hf' hp'
  exact ⟨g,(Lp.memLp g').ae_eq (tendstoInMeasure_ae_unique hm' hm),hg⟩

theorem test_limit (f : ℕ→X→ℝ) (hf : ∀ n,Integrable (f n) ν) {g : Lp ℝ 1 ν}
    (hg : Tendsto (fun n=>(hf n).toL1 (f n)) atTop (𝓝 g))
    {w : X→ℝ} (hw : AEStronglyMeasurable w ν) {B : ℝ} (hb : ∀ x,‖w x‖≤B) :
    Tendsto (fun n=>∫ x,w x*f n x ∂ν) atTop (𝓝 (∫ x,w x*g x ∂ν)) := by
  have hgI := L1.integrable_coeFn g
  have he (n : ℕ) : (∫ x, ‖f n x-g x‖ ∂ν)=dist ((hf n).toL1 (f n)) g := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toL1] with x hx
    rw [hx,Real.dist_eq,Real.norm_eq_abs]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun n=>dist ((hf n).toL1 (f n)) g) atTop (𝓝 0):=
    tendsto_iff_dist_tendsto_zero.mp hg
  apply squeeze_zero (fun n=>dist_nonneg) _ (by simpa only [mul_zero] using ht.const_mul B)
  intro n
  rw [Real.dist_eq,←Real.norm_eq_abs,←integral_sub ((hf n).bdd_mul hw (Eventually.of_forall hb))
    (hgI.bdd_mul hw (Eventually.of_forall hb)),←he,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (((hf n).bdd_mul hw (Eventually.of_forall hb)).sub (hgI.bdd_mul hw (Eventually.of_forall hb))).norm
    (((hf n).sub hgI).norm.const_mul B) ?_)
  intro x
  change ‖w x*f n x-w x*g x‖ ≤ B*‖f n x-g x‖
  rw [←mul_sub,norm_mul];exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
end MultiplicativeConvolutions.CommonLpBandLimit
