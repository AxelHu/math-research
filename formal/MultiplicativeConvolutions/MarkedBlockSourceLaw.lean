import MultiplicativeConvolutions.GenuineTypicalBlocks
import MultiplicativeConvolutions.OriginalCenterSurprisalMean
import MultiplicativeConvolutions.BlockedSpareResampling
/-! The original source is exactly the pushforward of the *same* full label posterior used in the small-ball theorem, times independent fair coins. No interchange between unrelated conditional versions is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.MarkedBlockSourceLaw
open Set MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.BlockedSpareResampling MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.BlockedAffineCoding MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.CanonicalBlockModel MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.OriginalCenterSurprisalMean MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ActualAffineCalendarCoding MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.EncodedBlockLaw MultiplicativeConvolutions.ProductSpareDisintegration
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.AveragedOriginalClockEntropy MultiplicativeConvolutions.OriginalStoppedConditionalMean
open scoped ENNReal ProbabilityTheory
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) {h : ℕ} (hh : 1<h)

def unpack (cal : Flat (fun i=>Letter (s i) (u i) (v i) hh)) (i : I) (n : ℕ) : ℝ×Bool := (cal (i,n)).val
def canon (x : Letters (fun i=>Fintype.card (Fin h→Fin (m i)))) (i : I) :=
    (canonicalCoding (C i) (u i) (v i) hh).code (fun n=>x (i,n))
def spare (a : ℝ) (cal : Flat (fun i=>Letter (s i) (u i) (v i) hh)) (w : I→ℕ→Fin 2) (i : I) :=
    blockNoise (b i) (s i) (u i) (v i) h a (unpack s u v hh cal i,w i)

omit [Fintype I] in
theorem measurable_canon : Measurable (canon C u v hh) :=
  measurable_pi_lambda _ (fun i=>((canonicalCoding (C i) (u i) (v i) hh).code_measurable).comp
    (measurable_pi_lambda _ (fun n=>measurable_pi_apply (i,n))))
omit [Fintype I] in
theorem measurable_spare {a : ℝ} (ha : 0<a) : Measurable (fun z : Flat (fun i=>Letter (s i) (u i) (v i) hh)×(I→ℕ→Fin 2)=>spare b s u v hh a z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  refine (measurable_blockNoise (b i) (s i) (u i) (v i) ha (zero_lt_one.trans hh)).comp ?_
  apply Measurable.prodMk _ ((measurable_pi_apply i).comp measurable_snd)
  apply measurable_pi_lambda
  intro n
  exact (measurable_of_finite (fun j : Letter (s i) (u i) (v i) hh=>j.val)).comp ((measurable_pi_apply (i,n)).comp measurable_fst)

theorem marked_law (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0<abs (s i j)) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (huv : ∀ i,u i≠v i) :
    let ρ:=fun i=>encodedBlockMeasure h (μ i)
    let g:=fun i=>observed (s i) (u i) (v i) hh
    let A:=calLaw ρ g
    let κ:=productPosterior (fun p : I×ℕ=>ρ p.1) (fun p=>g p.1)
    let coins:=Measure.pi (fun _ : I=>law fair)
    Measure.pi (fun i=>rawLaw (C i) (μ i))=((A ⊗ₘ κ).prod coins).map
      (fun z=>canon C u v hh z.1.2+spare b s u v hh a z.1.1 z.2) := by
  intro ρ g A κ coins
  let T (x : Path (fun i=>Fintype.card (Fin h→Fin (m i)))) := (calendarPath g x,flatLetters x)
  have hT : Measurable T := (measurable_calendarPath g).prodMk measurable_flatLetters
  have heq : (pathLaw ρ).map T=A ⊗ₘ κ:=actual_calendar_letter_disintegration ρ g
  let F := fun (z : (Flat (fun i=>Letter (s i) (u i) (v i) hh)×Letters (fun i=>Fintype.card (Fin h→Fin (m i))))×(I→ℕ→Fin 2))=>canon C u v hh z.1.2+spare b s u v hh a z.1.1 z.2
  have hF : Measurable F:= ((measurable_canon C u v hh).comp (measurable_snd.comp measurable_fst)).add
    ((measurable_spare b s u v hh ha).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let e (i : I) (p : (ℕ→BlockCode (m i) h)×(ℕ→Fin 2)):=blockCanonical (C i) (u i) (v i) hh p.1+
    blockNoise (b i) (s i) (u i) (v i) h a (blockCalendar (s i) (u i) (v i) hh p.1,p.2)
  have hm (i : I) : Measurable (e i):=((measurable_blockCanonical (C i) (u i) (v i) hh).comp measurable_fst).add
    ((measurable_blockNoise (b i) (s i) (u i) (v i) ha (zero_lt_one.trans hh)).comp
      (((measurable_blockCalendar (s i) (u i) (v i) hh).comp measurable_fst).prodMk measurable_snd))
  have HH:=product_of_resampled_arms (fun i=>law (ρ i)) (fun _ : I=>law fair) (fun i=>rawLaw (C i) (μ i)) e hm
    (fun i=>blocked_arm_resampling (C i) (μ i) (b i) (s i) (hC i) (hs i) ha (hA i) (huv i) hh)
  rw [←heq,←Measure.map_id (μ:=coins),Measure.map_prod_map (pathLaw ρ) coins hT measurable_id,Measure.map_map hF (hT.prodMap measurable_id)]
  convert HH using 1
  congr 1
  funext z i
  change (canonicalCoding (C i) (u i) (v i) hh).code (z.1 i) + blockNoise (b i) (s i) (u i) (v i) h a (_,z.2 i) =
    blockCanonical (C i) (u i) (v i) hh (z.1 i) + blockNoise (b i) (s i) (u i) (v i) h a (_,z.2 i)
  rw [canonical_code]
  apply congrArg (fun L=>blockCanonical (C i) (u i) (v i) hh (z.1 i)+blockNoise (b i) (s i) (u i) (v i) h a (L,z.2 i))
  funext n
  change (encodedSlope (s i) (z.1 i n), decide (z.1 i n∈encodedActive (u i) (v i) hh))=_
  unfold blockCalendar reveal
  by_cases hz : z.1 i n∈encodedActive (u i) (v i) hh <;> simp [hz]
end MultiplicativeConvolutions.MarkedBlockSourceLaw
