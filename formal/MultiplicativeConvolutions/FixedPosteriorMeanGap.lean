import MultiplicativeConvolutions.FixedCalendarPrefixLaw
import MultiplicativeConvolutions.IdentityFullPrefixEntropy
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! Turn the finite posterior words in the original entropy comparison
back into the full averaged physical identity entropy. Conditioning on
calendar symbols beyond the chosen fixed prefix is explicitly accounted
for via independent posterior marginals. -/
noncomputable section
namespace MultiplicativeConvolutions.FixedPosteriorMeanGap
open Set Filter MeasureTheory
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FinitePosteriorTable
open MultiplicativeConvolutions.FixedCalendarPrefixLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ} {V : I→Type*}
  [∀ i,Fintype (V i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)]
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha : ∀ i j,a≤clockDuration (s i) j)

include hC hs ha in
theorem posterior_mean_gap (K : ℕ) (t : ℝ) (ht : t≤(K:ℝ)*a)
    (v₀ : State I) (hv : ∀ i,|(v₀ i).2|≤1) (B : ℕ) (hB : ∀ i,(C i).D≤B) (hP : ∀ i,diameterBudget (idMatrix I) C i≤B) :
    let n := fun _:I=>K
    let ρ := fun j : Σ i,Fin (n i)=>μ j.1
    let G := fun j : Σ i,Fin (n i)=>g j.1
    let Y := fun w : Prefix n (fun i=>Fin (m i))=>centerFromWord C v₀ w
    (∑ z,prior ρ G z*H (row ρ G z) (fun w=>shiftedIndex (Real.exp t) 0 (Y w)))≤
      averageEntropy (idMatrix I) C B μ g t v₀+Real.log ((2*(B+1)+1)^(Fintype.card I):ℕ) := by
  intro n ρ G Y
  let Q := calLaw μ g
  let f (z : Prefix n V) := H (row ρ G z) (fun w=>shiftedIndex (Real.exp t) 0 (Y w))
  let A := calEntropy (idMatrix I) C B μ g t v₀
  let cst := Real.log ((2*(B+1)+1)^(Fintype.card I):ℕ)
  have hle (c : Flat V) : f (pre n c)≤A c+cst := by
    let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
    have h := full_fixed_gap C b s hC hs ha K t ht v₀ hv κ B hB hP
    have he (w : Prefix n (fun i=>Fin (m i))) : (κ.map (pre n)).real {w}=row ρ G (pre n c) w := by
      change (((productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c).map (pre (X:=fun i=>Fin (m i)) n)) {w}).toReal=_
      rw [posterior_pre (X:=fun i=>Fin (m i)) (L:=V) μ g n c,Measure.pi_singleton,ENNReal.toReal_prod]
      rfl
    rw [funext he] at h
    change |A c-f (pre n c)|≤cst at h
    linarith only [(abs_le.mp h).1]
  have hf : Integrable (fun c : Flat V=>f (pre n c)) Q := by
    apply Integrable.of_bound ((measurable_of_countable f).comp (measurable_pre n)).aestronglyMeasurable
    exact Eventually.of_forall (fun c=>Finset.single_le_sum (fun w _=>norm_nonneg (f w)) (Finset.mem_univ (pre n c)))
  have hA : Integrable A Q := by
    apply Integrable.of_bound ((measurable_calEntropy (idMatrix I) C B μ g t).comp
      ((measurable_const : Measurable (fun _ : Flat V=>v₀)).prodMk measurable_id)).aestronglyMeasurable
    apply Eventually.of_forall;intro c
    obtain ⟨h₀,h₁⟩ := calendar_entropy_band (idMatrix I) C B μ g t v₀ c
    exact (abs_of_nonneg h₀).le.trans h₁
  have h := integral_mono hf (hA.add (integrable_const cst)) hle
  change (∫ c,f (pre n c) ∂Q)≤∫ c,A c+cst ∂Q at h
  rw [integral_add hA (integrable_const cst),integral_const,probReal_univ,one_smul] at h
  exact (average_prefix μ g n f).symm.le.trans h
end MultiplicativeConvolutions.FixedPosteriorMeanGap
