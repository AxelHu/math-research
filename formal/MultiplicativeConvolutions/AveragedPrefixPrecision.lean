import MultiplicativeConvolutions.IntegratedPrefixEndpoints

/-! Independent random origins, including the original uniform cube, and a normalization lemma. -/
noncomputable section
namespace MultiplicativeConvolutions.AveragedPrefixPrecision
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


def shiftMean (S : Measure (J→ℝ)) (n a : ℝ) : ℝ :=
  ∫ u,rawMean P C μ g e hδ hE Q F n a (fun _=>u) ∂S

attribute [local irreducible] rawAt
set_option maxHeartbeats 550000 in
include hF in
theorem measurable_shift_rawMean (n a : ℝ) :
    Measurable (fun u : J→ℝ=>rawMean P C μ g e hδ hE Q F n a (fun _=>u)) := by
  let A (x : (J→ℝ)×Ω) := rawAt P C μ g e hδ hE n a (F x.2) x.1
  let R (x : (J→ℝ)×Ω) : (State I×Flat V)×(J→ℝ) := (F x.2,x.1)
  have hR : Measurable R := (hF.comp measurable_snd).prodMk measurable_fst
  have hm : Measurable A := (measurable_rawAt P C μ g e hδ hE n a).comp hR
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

include hF hPos in
theorem integral_shift_rawMean (S : Measure (J→ℝ)) [IsProbabilityMeasure S] (n a : ℝ) :
    Integrable (fun u : J→ℝ=>rawMean P C μ g e hδ hE Q F n a (fun _=>u)) S := by
  refine Integrable.of_bound (measurable_shift_rawMean P C μ g e hδ hE Q F hF n a).aestronglyMeasurable
    (wordBudget m δ n) (Eventually.of_forall fun u=>?_ )
  have hb : ∀ᵐ x ∂Q,‖rawAt P C μ g e hδ hE n a (F x) u‖≤wordBudget m δ n := hPos.mono fun x hx=>by
    have h := rawAt_band P C μ g e hδ hE n a (F x) u hx
    rw [Real.norm_of_nonneg h.1];exact h.2
  simpa only [rawMean,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

include hF hPos in
theorem shiftMean_close (S : Measure (J→ℝ)) [IsProbabilityMeasure S] (n a c d : ℝ)
    (hh : ∀ u : J→ℝ,|rawMean P C μ g e hδ hE Q F n a (fun _=>u)-c|≤d) :
    |shiftMean P C μ g e hδ hE Q F S n a-c|≤d := by
  have hi := integral_shift_rawMean P C μ g e hδ hE Q F hF hPos S n a
  let f (u : J→ℝ) := rawMean P C μ g e hδ hE Q F n a (fun _=>u)
  have hi' : Integrable f S := hi
  change |(∫ u,f u ∂S)-c|≤d
  calc
    _ = |∫ u,f u-c ∂S| := by rw [integral_sub hi' (integrable_const c)];simp
    _ ≤ ∫ u,|f u-c| ∂S := abs_integral_le_integral_abs
    _ ≤ ∫ _ : J→ℝ,d ∂S := integral_mono (hi'.sub (integrable_const c)).abs (integrable_const d) hh
    _ = d := by simp

open Topology in
theorem normalize_comparison (f s : ℕ→ℝ) (d c : ℝ)
    (hr : Tendsto (fun n=>s n/(n:ℝ)) atTop (𝓝 d))
    (hh : ∀ ε>0,∃ N : ℕ,∀ n≥N,|f n-s n|≤ε*(n:ℝ)+c) :
    Tendsto (fun n=>f n/(n:ℝ)) atTop (𝓝 d) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have ht : 0<ε/4 := by linarith
  obtain ⟨N₀,h₀⟩ := Metric.tendsto_atTop.mp hr (ε/4) ht
  obtain ⟨N₁,h₁⟩ := hh (ε/4) ht
  obtain ⟨N₂,h₂⟩ := exists_nat_ge (c/(ε/4))
  refine ⟨max 1 (max N₀ (max N₁ N₂)),fun n hn=>?_⟩
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hng : N₂≤n := by omega
  have hc : c≤(n:ℝ)*(ε/4) := (div_le_iff₀ ht).mp (h₂.trans (by exact_mod_cast hng))
  have hd := h₁ n (by omega)
  have hs := h₀ n (by omega)
  rw [Real.dist_eq] at hs ⊢
  calc
    _ ≤ |f n/(n:ℝ)-s n/(n:ℝ)|+|s n/(n:ℝ)-d| := abs_sub_le _ _ _
    _ < ε := by
      rw [←sub_div,abs_div,abs_of_pos hnp]
      have h : |f n-s n|/(n:ℝ)≤ε/2 := (div_le_iff₀ hnp).mpr (by linarith only [hd,hc])
      linarith only [h,hs,hε]

end MultiplicativeConvolutions.AveragedPrefixPrecision
