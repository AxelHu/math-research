import PeakFlat.FourierQuadratic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Actual independent arrays, including the clock-stopped contraction
arrays in the manuscript. The inner-frequency Gaussian and fixed-annulus
exponential bounds use their genuine product characteristic formula. -/
noncomputable section
namespace PeakFlat.ActualArray
open MeasureTheory Measure Set Metric Real Complex Finset
open LowPassSchwartz ActualFourierLaw FourierQuadratic
open scoped RealInnerProductSpace ENNReal
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {J : Type*} [Fintype J]

def arrayLaw (ν : Measure V) (L : J→(V→L[ℝ] W)) : Measure W :=
  (Measure.pi (fun _ : J=>ν)).map (fun x : J→V=>∑ i,L i (x i))

instance arrayLaw_probability (ν : Measure V) [IsProbabilityMeasure ν] (L : J→(V→L[ℝ] W)) :
    IsProbabilityMeasure (arrayLaw ν L) :=
  isProbabilityMeasure_map (by
    exact (show Measurable (fun x : J→V=>∑ i,L i (x i)) from by fun_prop).aemeasurable)

theorem arrayLaw_fourier (ν : Measure V) [IsProbabilityMeasure ν]
    (L : J→(V→L[ℝ] W)) (u : W) :
    fourier (arrayLaw ν L) u=∏ i,fourier ν ((L i).adjoint u) := by
  classical
  have hL : Measurable (fun x : J→V=>∑ i,L i (x i)) := by fun_prop
  rw [fourier_eq_integral,arrayLaw,integral_map hL.aemeasurable (phase_measurable u).aestronglyMeasurable]
  have e (x : J→V) : phase u (∑ i,L i (x i))=∏ i,phase ((L i).adjoint u) (x i) := by
    simp only [phase, sum_inner,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    exact Finset.prod_congr rfl (fun i _=>by rw [← (L i).adjoint_inner_right])
  simp_rw [e,fourier_eq_integral]
  exact integral_fintype_prod_eq_prod _

theorem arrayLaw_local_gaussian (ν : Measure V) [IsProbabilityMeasure ν]
    (L : J→(V→L[ℝ] W)) (u : W) {c r E : ℝ} (hc : 0≤c)
    (hGaussian : ∀ v : V,‖v‖≤r → ‖fourier ν v‖≤Real.exp (-c*‖v‖^2))
    (hNear : ∀ i,‖(L i).adjoint u‖≤r)
    (hEnergy : E*‖u‖^2≤∑ i,‖(L i).adjoint u‖^2) :
    ‖fourier (arrayLaw ν L) u‖≤Real.exp (-c*E*‖u‖^2) := by
  rw [arrayLaw_fourier,norm_prod]
  calc
    _ ≤ ∏ i,Real.exp (-c*‖(L i).adjoint u‖^2) :=
      Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>hGaussian _ (hNear i))
    _ = Real.exp (-c*∑ i,‖(L i).adjoint u‖^2) := by rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonpos_left hEnergy (neg_nonpos.mpr hc)

theorem arrayLaw_decay_on_many_blocks (ν : Measure V) [IsProbabilityMeasure ν]
    (L : J→(V→L[ℝ] W)) (u : W) (G : Finset J) {q : ℝ}
    (hGap : ∀ i∈G,‖fourier ν ((L i).adjoint u)‖≤q) :
    ‖fourier (arrayLaw ν L) u‖≤q^G.card := by
  classical
  rw [arrayLaw_fourier,norm_prod]
  calc
    _ ≤ ∏ i,if i∈G then q else (1:ℝ) :=
      Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>by
        by_cases hi : i∈G
        · rw [if_pos hi]; exact hGap i hi
        · rw [if_neg hi]
          exact fourier_norm_le_one _ _)
    _ = _ := by
      have e : Finset.univ.filter (fun i=>i∈G)=G := by ext i; simp
      rw [← Finset.prod_filter,e,Finset.prod_const]

theorem compact_annulus_uniform_gap (ν : Measure V) [IsProbabilityMeasure ν]
    (hStrict : ∀ x : V,x≠0 → ‖fourier ν x‖<1) {a b : ℝ} (ha : 0<a) :
    ∃ q∈Set.Ico (0:ℝ) 1,∀ u : V,a≤‖u‖ → ‖u‖≤b → ‖fourier ν u‖≤q := by
  let S := closedBall (0:V) b ∩ {u : V | a≤‖u‖}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  by_cases h : S.Nonempty
  · obtain ⟨z,hz,hMax⟩ := hS.exists_isMaxOn h (fourier_continuous ν).norm.continuousOn
    refine ⟨‖fourier ν z‖,⟨norm_nonneg _,hStrict z (norm_pos_iff.mp (ha.trans_le hz.2))⟩,?_ ⟩
    exact fun u hLo hHi=>hMax ⟨mem_closedBall_zero_iff.mpr hHi,hLo⟩
  · refine ⟨0,⟨le_rfl,zero_lt_one⟩,fun u hLo hHi=>?_⟩
    exact (h ⟨u,mem_closedBall_zero_iff.mpr hHi,hLo⟩).elim

theorem arrayLaw_exponential_annulus (ν : Measure V) [IsProbabilityMeasure ν]
    (hStrict : ∀ x : V,x≠0 → ‖fourier ν x‖<1) {a b : ℝ} (ha : 0<a) :
    ∃ q∈Set.Ico (0:ℝ) 1,∀ (L : J→(V→L[ℝ] W)) (u : W) (G : Finset J),
      (∀ i∈G,a≤‖(L i).adjoint u‖ ∧ ‖(L i).adjoint u‖≤b) →
        ‖fourier (arrayLaw ν L) u‖≤q^G.card := by
  obtain ⟨q,hq,H⟩ := compact_annulus_uniform_gap ν hStrict (b:=b) ha
  exact ⟨q,hq,fun L u G h=>arrayLaw_decay_on_many_blocks ν L u G
    (fun i hi=>H _ (h i hi).1 (h i hi).2)⟩

#print axioms arrayLaw_exponential_annulus
#print axioms arrayLaw_fourier
#print axioms arrayLaw_local_gaussian
#print axioms arrayLaw_decay_on_many_blocks
end PeakFlat.ActualArray
