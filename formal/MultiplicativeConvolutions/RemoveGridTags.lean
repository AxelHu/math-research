import MultiplicativeConvolutions.IntegratedPrefixEndpoints

/-! Compare the untagged fine entropy and the unit-mesh entropy under arbitrary
known shifts. The denominator may depend on the tolerance but is eliminated
from both endpoints, at constant grid cost and a single sublinear type cost. -/
noncomputable section
namespace MultiplicativeConvolutions.RemoveGridTags
open Set MeasureTheory Filter
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.OriginalSuccessiveBitIncrement
open MultiplicativeConvolutions.OriginalTaggedReportMean
open MultiplicativeConvolutions.TaggedEndpointLists
open MultiplicativeConvolutions.RawPrefixReadout
open MultiplicativeConvolutions.DisclosureBudget
open MultiplicativeConvolutions.AveragedTaggedIncrement
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.IntegratedPrefixEndpoints
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)
  {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
  (F : Ω→State I×Flat V) (hF : Measurable F) (hPos : ∀ᵐ x ∂Q,∀ i,0≤((F x).1 i).1)

theorem dyadic_ceiling (B : ℝ) (hB : 0≤B) (n : ℕ) (hn : 1≤n) :
    ∃ L : ℕ, Real.exp (B*n) ≤ (2:ℝ)^L ∧ (L:ℝ)≤(B/Real.log 2+1)*n := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  let t := B*(n:ℝ)/Real.log 2
  refine ⟨⌈t⌉₊,?_,?_⟩
  · have h := (div_le_iff₀ hl).mp (Nat.le_ceil t)
    have he := Real.exp_le_exp.mpr h
    simpa only [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] using he
  · have h := (Nat.ceil_lt_add_one (show 0≤t from div_nonneg (mul_nonneg hB (Nat.cast_nonneg _)) hl.le)).le
    have h₁ : (1:ℝ)≤n := by exact_mod_cast hn
    have ht : t=B/Real.log 2*(n:ℝ) := by dsimp only [t];ring
    linarith only [h,h₁,ht]

include hF hPos in
theorem raw_extra_precision_difference (B : ℝ) (hB : 0≤B)
    (hTagged : ∀ ε>0,∃ q : ℕ,Odd q ∧ 0<q ∧ ∃ N : ℕ,∀ n≥N,∀ L : ℕ,(L:ℝ)≤(B/Real.log 2+1)*(n:ℝ)→
      (meanTagged P C μ g e hδ hE Q F n ((2:ℝ)^L) q-meanTagged P C μ g e hδ hE Q F n 1 q)/(q:ℝ)≤ε*(n:ℝ)) :
    ∀ ε>0,∃ N : ℕ,∀ n≥N,∀ (u v : Ω→J→ℝ),Measurable u→Measurable v→
      |rawMean P C μ g e hδ hE Q F n (Real.exp (B*n)) u-rawMean P C μ g e hδ hE Q F n 1 v|≤ε*(n:ℝ) := by
  intro ε hε
  have hThird : 0<ε/3 := by linarith
  obtain ⟨q,_,hq,N₀,hTag⟩ := hTagged (ε/3) hThird
  obtain ⟨c,hType⟩ := disclosure_sublinear (V:=V) (m:=m) δ hδ (ε/3) hThird
  let cost := Real.log (5^(Fintype.card J):ℕ)
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge ((2*cost+c)/(ε/3))
  refine ⟨max 1 (max N₀ N₁),fun n hn u v hu hv=>?_⟩
  have hn₁ := (le_max_left 1 (max N₀ N₁)).trans hn
  have hn₀ := (le_max_left N₀ N₁).trans ((le_max_right 1 (max N₀ N₁)).trans hn)
  have hnN := (le_max_right N₀ N₁).trans ((le_max_right 1 (max N₀ N₁)).trans hn)
  have hn' : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hc : 2*cost+c≤(n:ℝ)*(ε/3) := (div_le_iff₀ hThird).mp (hN₁.trans (by exact_mod_cast hnN))
  have hT := hType n hn'
  obtain ⟨L,hScale,hL⟩ := dyadic_ceiling B hB n hn₁
  let a := Real.exp (B*n)
  have ha : 0<a := Real.exp_pos _
  have hOne : 1≤a := Real.one_le_exp (mul_nonneg hB hn')
  let G := rawMean P C μ g e hδ hE Q F n a u
  let G₀ := rawMean P C μ g e hδ hE Q F n 1 v
  let V₁ := meanTagged P C μ g e hδ hE Q F n ((2:ℝ)^L) q
  let V₀ := meanTagged P C μ g e hδ hE Q F n 1 q
  let T := typeBudget V m δ n
  have h1 := integrated_fine_endpoint P C μ g e hδ hE Q F hF hPos n a ((2:ℝ)^L) ha.le
    (by positivity) hScale q u hu
  change (q:ℝ)*G≤V₁+(q:ℝ)*cost at h1
  have h2 := integrated_coarse_endpoint P C μ g e hδ hE Q F hF hPos n 1 hn' (by norm_num) q v hv
  change V₀≤(q:ℝ)*(G₀+cost+T) at h2
  have h3 := (div_le_iff₀ hq').mp (hTag n hn₀ L hL)
  change V₁-V₀≤_ at h3
  have hUp : G-G₀≤ε/3*n+2*cost+T := by
    apply (mul_le_mul_iff_right₀ hq').mp
    linarith only [h1,h2,h3]
  have h4 := integrated_fine_endpoint P C μ g e hδ hE Q F hF hPos n 1 a (by norm_num) ha hOne 1 v hv
  have h5 := integrated_coarse_endpoint P C μ g e hδ hE Q F hF hPos n a hn' ha 1 u hu
  simp only [Nat.cast_one,one_mul] at h4 h5
  have hLo : G₀≤G+2*cost+T := by linarith only [h4,h5]
  change |G-G₀|≤_
  change T≤_ at hT
  exact abs_le.mpr ⟨by nlinarith only [hLo,hc,hT,mul_nonneg hε.le hn'],by nlinarith only [hUp,hc,hT]⟩

end MultiplicativeConvolutions.RemoveGridTags
