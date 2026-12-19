import ConditionalPowers.ProductNodeMass
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalPotentialRow
open ActualBlockCenters ActualBlockUpdate ProductNodeMass NormalizedCopies
variable {X I U K J V:Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype I] in
/-- A conditional Gaussian test is a row budget on the *original
tuple masses*. Zero-probability parents are handled without invoking
the conditional test. The change of target is at the true descendant
mean and has exactly the original Gaussian scale. -/
theorem row_step (μ:Measure X) [IsFiniteMeasure μ] (W:X→I) (hw:Measurable W) (G:X→K) (hg:Measurable G)
    (par:K→I) (href:∀ x,par (G x)=W x) (T:X→U) (ht:Measurable T) (Z:U→V) (v:J→I)
    (s σ α B:ℝ) (hσ:0<σ) (target:V) :
    let θ:=fun j=>ProbabilityTheory.cond μ (W ⁻¹' {v j})
    let p:=fun j=>row (θ j) G T
    let z:=fun j=>inc (θ j) G T Z s
    let m:=fun (_:J) i=>total (ProbabilityTheory.cond μ (W ⁻¹' {i})) T Z
    let m':=fun (_:J) i=>total (ProbabilityTheory.cond μ (G ⁻¹' {i})) T Z
    let Y:=s • (target-normalizedPosition m v)
    ((∀ j,μ (W ⁻¹' {v j})≠0) → (∑ w:J→K,(∏ j,p j (w j))*exp (-α*dist Y (normalizedPosition z w)^2/σ^2))
      ≤B*exp (-α*‖Y‖^2)) →
    (∑ w:J→K with (fun j=>par (w j))=v,(∏ j,μ.real (G ⁻¹' {w j}))*
       exp (-α*‖(s/σ) • (target-normalizedPosition m' w)‖^2))≤
    B*(∏ j,μ.real (W ⁻¹' {v j}))*exp (-α*‖Y‖^2) := by
  intro θ p z m m' Y H
  let A:=∏ j,μ.real (W ⁻¹' {v j})
  let S:=univ.filter (fun w:J→K=>(fun j=>par (w j))=v)
  let q:=fun w:J→K=>∏ j,p j (w j)
  let F:=fun w:J→K=>exp (-α*dist Y (normalizedPosition z w)^2/σ^2)
  have eq:(∑ w∈S,(∏ j,μ.real (G ⁻¹' {w j}))*exp (-α*‖(s/σ) • (target-normalizedPosition m' w)‖^2))
      =A*(∑ w∈S,q w*F w) := by
    rw [mul_sum];apply sum_congr rfl;intro w hS
    have hw':∀ j,par (w j)=v j:=fun j=>congrFun (mem_filter.mp hS).2 j
    have he:=tuple_weights μ W hw G hg par href T ht v w hw'
    change (∏ j,μ.real (G ⁻¹' {w j}))=A*q w at he
    rw [he,mul_assoc]
    by_cases hq:q w=0
    · simp [hq]
    have he':normalizedPosition z w=s • (normalizedPosition m' w-normalizedPosition m v):=
      original_child_means μ W hw G hg par href T ht Z v w s hw' hq
    have hvec:(s/σ) • (target-normalizedPosition m' w)=σ⁻¹ • (Y-normalizedPosition z w):=by
      rw [he'];change _=σ⁻¹ • (s • (target-normalizedPosition m v)-s • (normalizedPosition m' w-normalizedPosition m v))
      rw [←smul_sub,smul_smul,show σ⁻¹*s=s/σ by ring];congr 1;abel
    have hpot:exp (-α*‖(s/σ) • (target-normalizedPosition m' w)‖^2)=F w:=by
      dsimp only [F];rw [hvec,norm_smul_of_nonneg (inv_nonneg.mpr hσ.le),mul_pow,dist_eq_norm]
      congr 1;ring
    rw [hpot]
  rw [eq]
  by_cases hA:A=0
  · change A*_≤B*A*_;simp [hA]
  have hn:∀ j,μ (W ⁻¹' {v j})≠0:=by
    intro j h
    apply hA;apply prod_eq_zero (mem_univ j);simp only [measureReal_def,h,ENNReal.toReal_zero]
  have hr:(∑ w∈S,q w*F w)≤∑ w,q w*F w:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _=>mul_nonneg
    (prod_nonneg (fun j _=>sum_nonneg (fun _ _=>measureReal_nonneg))) (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left (hr.trans (H hn)) (prod_nonneg (fun _ _=>measureReal_nonneg))).trans_eq (by ring)
#print axioms row_step
end ConditionalPowers.OriginalPotentialRow
