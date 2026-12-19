import MultiplicativeConvolutions.RawBlockAddresses
import MultiplicativeConvolutions.AnalyticZeroExtension
/-! The density partition can be read on the original unblocked independent symbols. Each member fixes one honest finite prefix per coordinate; it is not a measurable subset obtained by trimming a cylinder. -/
noncomputable section
namespace MultiplicativeConvolutions.RawCodedDensityCover
open Set MeasureTheory Filter
open MultiplicativeConvolutions.RawBlockAddresses MultiplicativeConvolutions.OriginalMainMeasurable
open MultiplicativeConvolutions.OriginalDensityCover MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.RepresentativeDiscard MultiplicativeConvolutions.RootClockCylinders MultiplicativeConvolutions.FirstGoodCylinders
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.BlockedAffineCoding MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.EncodedBlockLaw MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.TrueCylinderGeometry
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} {q : ℕ}
-- Index by tagged blocks, countable even if some original alphabet has only one symbol.
def rawAt (h : ℕ) (μ : Measure (Path m)) (O : Path m→V q) (S : Set (Path m)) : Prop :=
  ∃ (T : Set (ℕ×Key (Alphabet m h))) (D : T→Set (Path m)), (⋃ t,D t)=ᵐ[μ]S ∧ Pairwise (fun t t'=>Disjoint (D t) (D t')) ∧
    ∀ t,MeasurableSet (D t) ∧ 0<μ (D t) ∧ (∃ (w : Path m) (k : I→ℕ),D t={v | ∀ i j,j<k i→w i j=v i j}) ∧
    hasDensity ((condition μ (D t)).map O)
omit [Fintype I] in
theorem raw_congr (h : ℕ) (μ : Measure (Path m)) (O O' : Path m→V q) (S : Set (Path m)) (hc : rawAt h μ O S)
    (he : ∀ x∈S,O x=O' x) : rawAt h μ O' S:=by
  obtain ⟨T,D,hu,hd,hD⟩:=hc
  refine ⟨T,D,hu,hd,?_⟩
  intro t
  obtain ⟨hm,hp,hw,hh⟩:=hD t
  refine ⟨hm,hp,hw,?_⟩
  have hev : O=ᵐ[condition μ (D t)]O':=Measure.ae_smul_measure ((ae_restrict_iff' hm).2
    (hu.mono (fun z hz hzt=>he z (Eq.mp hz (mem_iUnion.mpr ⟨t,hzt⟩))))) _
  simpa only [Measure.map_congr hev] using hh
theorem lift_original [∀ i,NeZero (m i)] [NeZero q] (C : ∀ i,CodingData (E i) (m i))
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (s : ∀ i,Fin (m i)→ℝ) {h : ℕ} (hh : 1<h)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hs : ∀ i j,0<abs (s i j)) (F : (I→ℝ)→Fin q→ℝ) (hf : Measurable F) (Ω : Set (I→ℝ))
    (hblock : blockConclusion C μ s h hh ha hA hs F Ω) :
    rawAt h (pathLaw μ) (fun w=>eucl (F (point C w))) (point C ⁻¹' Ω) := by
  let hh' :=zero_lt_one.trans hh
  let sm:=fun i=>encodedSlope (h:=h) (s i)
  let ρ:=fun i=>encodedBlockMeasure h (μ i)
  let Src:=fun i=>blockedCoding (C i) hh'
  let P:=pathLaw μ
  let Q:=pathLaw ρ
  let e:=pack (m:=m) (h:=h)
  let hq:=mul_pos (Nat.cast_pos.mpr hh' : 0<(h:ℝ)) ha
  let hmin:=fun i j=>block_time_min (s i) (hs i) (hA i) (h:=h) j
  let k:=fun n:ℕ=>key sm hq hmin n
  obtain ⟨g,hu,hd,hD⟩:=hblock
  let T:=Tag k g
  let B:=fun t:T=>piece k g t
  let D:=fun t:T=>e ⁻¹' B t
  have he : P.map e=Q:=pack_law μ hh'
  have heM : Measurable e:=measurable_pack
  have heP (w):=pack_point C hh' w
  have hreg : e ⁻¹' (point Src ⁻¹' Ω)=point C ⁻¹' Ω:=by ext w;change point Src (e w)∈Ω ↔ point C w∈Ω;rw [heP]
  refine ⟨{t | selected k g t},D,?_,fun t t' h=>Disjoint.preimage e (hd h),?_⟩
  · have heq:=((show MeasurePreserving e P Q from ⟨heM,he⟩).quasiMeasurePreserving.preimage_ae_eq hu)
    change (e ⁻¹' ⋃ t:T,B t)=ᵐ[P](e ⁻¹' (point Src ⁻¹' Ω)) at heq
    rw [preimage_iUnion,hreg] at heq
    exact heq
  · intro t
    obtain ⟨hm,hp,hden⟩:=hD t
    have hp' : 0<P (D t):=by rw [show P (D t)=Q (B t) by rw [←he,Measure.map_apply heM hm]];exact hp
    obtain ⟨w,hw⟩:=nonempty_of_measure_ne_zero hp'.ne'
    have hkw : k t.val.1 (e w)=t.val.2:=hw
    refine ⟨heM hm,hp',⟨w,(fun i=>rootCut sm hq hmin t.val.1 (e w) i*h),?_⟩,?_⟩
    · ext v
      change k t.val.1 (e v)=t.val.2 ↔ _
      rw [←hkw,eq_comm]
      exact exact_raw_prefix sm hq hmin hh' t.val.1 w v
    · let O:=fun w=>eucl (F (point Src w))
      have hO : Measurable O:=continuous_eucl.measurable.comp (hf.comp (point_continuous Src).measurable)
      have hdens : (condition P (D t)).map (fun w=>eucl (F (point C w)))=(condition Q (B t)).map O:=by
        have hcomp : (fun w=>eucl (F (point C w)))=O ∘ e:=funext (fun w=>congrArg (fun y=>eucl (F y)) (heP w).symm)
        rw [hcomp,←Measure.map_map hO heM,conditional_map P e heM (B t) hm,he]
      rw [hdens];exact hden
end MultiplicativeConvolutions.RawCodedDensityCover
