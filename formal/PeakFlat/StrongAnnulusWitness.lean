import PeakFlat.ActualMeshRate
import PeakFlat.UniformStrongBlockCount
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

/-! The annulus sees at least b*m factors, where b is the exact count
of nonzero adjoint blocks and m is the number of copies. -/
noncomputable section
namespace PeakFlat.StrongAnnulusWitness
open MeasureTheory Measure Set Filter Finset
open ActualFourierLaw ActualMeshRate UniformStrongBlockCount
open scoped ENNReal

variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
local instance : DecidableEq I := Classical.decEq I

omit [FiniteDimensional ℝ V] [BorelSpace V] [Nontrivial V] in
theorem fourier_tail_below_peak_threshold (ν : Measure V) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : peakHeight ν<t) : ∃ Q≥1,∀ v : V,Q≤‖v‖ → ‖fourier ν v‖≤t := by
  have he : ∀ᶠ v : V in infinity V,‖fourier ν v‖<t :=
    eventually_lt_of_limsup_lt ht (by exact ⟨1,eventually_map.mpr (Eventually.of_forall (fourier_norm_le_one ν))⟩)
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (eventually_comap.mp he)
  refine ⟨max 1 Q,le_max_left _ _,fun v hv=>?_⟩
  exact (hQ _ ((le_max_right _ _).trans hv) v rfl).le

omit [BorelSpace V] [Nontrivial V] in
theorem strong_annulus_witness (ν : Measure V) [IsProbabilityMeasure ν]
    (B : I→W→L[ℝ] V) {b : ℕ} (hB : ∀ x≠0,∃ G : Finset I,b≤G.card ∧ ∀ i∈G,B i x≠0)
    {a t : ℝ} (ha : 0<a) (ht : peakHeight ν<t) :
    ∃ K≥1,∀ (m : ℕ),0<m → ∀ (L : (Σ _ : Fin m,I)→V→L[ℝ] W),
      (∀ j i x,(a/Real.sqrt (m:ℝ))*‖B i x‖≤‖(L ⟨j,i⟩).adjoint x‖) →
      ∀ x : W,K*Real.sqrt (m:ℝ)≤‖x‖ →
        ∃ G : Finset (Σ _ : Fin m,I),b*m≤G.card ∧
          ∀ z∈G,‖fourier ν ((L z).adjoint x)‖≤t := by
  obtain ⟨c,hc,hMin⟩ := uniform_many_large_blocks B b hB
  obtain ⟨Q,hQ,hTail⟩ := fourier_tail_below_peak_threshold ν ht
  let K := max 1 (Q/(a*c))
  refine ⟨K,le_max_left _ _,fun m hm L hL x hx=>?_⟩
  obtain ⟨G,hG,hBounds⟩ := hMin x
  refine ⟨(univ : Finset (Fin m)).sigma (fun _=>G),?_ ,?_⟩
  · rw [Finset.card_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm b]
    exact Nat.mul_le_mul_left m hG
  · intro z hz
    apply hTail
    have hDesired : Q≤a*c*K :=
      (div_le_iff₀ (mul_pos ha hc)).mp (le_max_right _ _) |>.trans_eq (mul_comm _ _)
    have hS : 0<Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have H := hBounds z.2 (mem_sigma.mp hz).2
    calc
      _ ≤ a*c*K := hDesired
      _ = (a/Real.sqrt (m:ℝ))*(c*(K*Real.sqrt (m:ℝ))) := by field_simp
      _ ≤ (a/Real.sqrt (m:ℝ))*‖B z.2 x‖ :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx hc.le).trans H) (by positivity)
      _ ≤ _ := hL z.1 z.2 x

#print axioms strong_annulus_witness
end PeakFlat.StrongAnnulusWitness
