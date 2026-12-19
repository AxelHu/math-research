import MultiplicativeConvolutions.BlockedSpareCoefficients
import MultiplicativeConvolutions.ProductSpareDisintegration

/-! Actual simultaneous front-pair exchange for every suffix in each
fixed-length block, and the independent product disintegration for
the original finite list of arms. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockedSpareResampling
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.FullSpareResampling
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.SpareInvolutionLaw
open MultiplicativeConvolutions.RevealedLabelSparseNoise
open MultiplicativeConvolutions.ProductSpareDisintegration
open scoped ENNReal

variable {m h : ℕ} [NeZero m] {E : Set ℝ}

def pairGap (t s : Fin m→ℝ) (u v : Fin m) := (t v+s v*t u)-(t u+s u*t v)

def blockCanonical (C : CodingData E m) (u v : Fin m) (hh : 1<h)
    (w : ℕ→BlockCode m h) : ℝ :=
  (blockedCoding C (zero_lt_one.trans hh)).code
    (fun j=>orientedCanon (encodedFront u v hh) (encodedSide u v hh) (w j))

def blockCalendar (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) : (ℕ→BlockCode m h)→Calendar :=
  reveal (encodedSlope s) (encodedActive u v hh)

def blockNoise (t s : Fin m→ℝ) (u v : Fin m) (h : ℕ) (a : ℝ) :
    Calendar×(ℕ→Fin 2)→ℝ :=
  labelNoise (Real.exp (-((h:ℝ)*a))) (pairGap t s u v)

theorem measurable_blockCanonical (C : CodingData E m) (u v : Fin m) (hh : 1<h) :
    Measurable (blockCanonical C u v hh) :=
  (blockedCoding C (zero_lt_one.trans hh)).code_measurable.comp
    (measurable_pi_lambda _ (fun j=>(measurable_of_countable (orientedCanon (encodedFront u v hh) (encodedSide u v hh))).comp (measurable_pi_apply j)))

theorem measurable_blockCalendar (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) :
    Measurable (blockCalendar s u v hh) := measurable_reveal _ _

omit [NeZero m] in
theorem measurable_blockNoise (t s : Fin m→ℝ) (u v : Fin m) {a : ℝ} (ha : 0<a) (hh : 0<h) :
    Measurable (blockNoise t s u v h a) := by
  have h0 : (0:ℝ)<h := by exact_mod_cast hh
  exact measurable_labelNoise (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos h0 ha))) _

theorem blocked_arm_resampling
    (C : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (t s : Fin m→ℝ) (hC : ∀ i z,(C.S i).map z=t i+s i*z)
    (hs : ∀ i,0< |s i|) {a : ℝ} (ha : 0<a) (hA : ∀ i,a≤clockDuration s i)
    {u v : Fin m} (huv : u≠v) (hh : 1<h) :
    rawLaw C μ = ((law (encodedBlockMeasure h μ)).prod (law fair)).map
      (fun p=>blockCanonical C u v hh p.1+blockNoise t s u v h a (blockCalendar s u v hh p.1,p.2)) := by
  classical
  have hh0 : 0<h := zero_lt_one.trans hh
  have h0 : (0:ℝ)<h := by exact_mod_cast hh0
  have hℓ : 0<(h:ℝ)*a := mul_pos h0 ha
  have hBound (i : BlockCode m h) : (h:ℝ)*a≤clockDuration (encodedSlope s) i :=
    block_clock_lower s hs hA (decode i)
  calc
    _ = rawLaw (blockedCoding C hh0) (encodedBlockMeasure h μ) := (blocked_rawLaw C hh0 μ).symm
    _ = _ := by
      rw [actual_spare_involution_disintegration (blockedCoding C hh0) (encodedShift C) (encodedSlope s)
        (fun i z=>blocked_map_affine C t s hC hh0 i z)
        (fun i=>blockSlope_ne_zero s hs (decode i)) hℓ hBound (encodedBlockMeasure h μ)
        (encodedFront u v hh) (encodedSide u v hh) (encodedFront_preserves_atom μ u v hh)
        (encodedFront_preserves_slope s u v hh) (encodedActive u v hh) (pairGap t s u v)
        (encodedFront_shift_gap C t s hC huv hh)]
      apply congrArg (fun f=>((law (encodedBlockMeasure h μ)).prod (law fair)).map f)
      funext p
      change blockCanonical C u v hh p.1 + _ =
        blockCanonical C u v hh p.1+labelNoise (Real.exp (-((h:ℝ)*a))) (pairGap t s u v)
          (reveal (encodedSlope s) (encodedActive u v hh) p.1,p.2)
      rw [labelNoise_reveal (encodedSlope s) (fun i=>blockSlope_ne_zero s hs (decode i)) hBound]

omit [NeZero m] in
theorem blocked_spare_nontrivial (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (u v : Fin m) (hu : 0<μ {u}) (hv : 0<μ {v}) (hh : 1<h) :
    (encodedBlockMeasure h μ).real (encodedActive u v hh)ᶜ<1 := by
  have hpos := encoded_active_positive_mass μ u v hu hv hh
  have hmeas : MeasurableSet (encodedActive u v hh) := (Set.to_countable _).measurableSet
  have hPos' : 0<(encodedBlockMeasure h μ).real (encodedActive u v hh) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub hmeas]
  exact sub_lt_self _ hPos'

variable {I : Type*} [Fintype I]

theorem actual_blocked_multiarm_disintegration {n : I→ℕ} [∀ i,NeZero (n i)] {K : I→Set ℝ}
    (C : ∀ i,CodingData (K i) (n i)) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (t s : ∀ i,Fin (n i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=t i j+s i j*z)
    (hs : ∀ i j,0< |s i j|) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (u v : ∀ i,Fin (n i)) (huv : ∀ i,u i≠v i) (hh : 1<h)
    (f : (I→ℝ)→ℝ≥0∞) (hf : Measurable f) :
    let base := Measure.pi (fun i=>law (encodedBlockMeasure h (μ i)))
    let ρ := Measure.pi (fun _ : I=>law fair)
    let cal (p : ∀ i,ℕ→BlockCode (n i) h) (i : I) := blockCalendar (s i) (u i) (v i) hh (p i)
    let canonical (p : ∀ i,ℕ→BlockCode (n i) h) (i : I) := blockCanonical (C i) (u i) (v i) hh (p i)
    let noise (p : (I→Calendar)×(I→ℕ→Fin 2)) (i : I) :=
      blockNoise (t i) (s i) (u i) (v i) h a (p.1 i,p.2 i)
    (∫⁻ y,f y ∂Measure.pi (fun i=>rawLaw (C i) (μ i))) =
      ∫⁻ l,∫⁻ x,∫⁻ z,f (x+z) ∂(ρ.map (fun w=>noise (l,w)))
        ∂(condDistrib canonical cal base l) ∂(base.map cal) :=
  actual_multiarm_conditional_resampling (fun i=>law (encodedBlockMeasure h (μ i)))
    (fun _=>law fair) (fun i=>rawLaw (C i) (μ i))
    (fun i=>blockCalendar (s i) (u i) (v i) hh) (fun i=>measurable_blockCalendar (s i) (u i) (v i) hh)
    (fun i=>blockCanonical (C i) (u i) (v i) hh) (fun i=>measurable_blockCanonical (C i) (u i) (v i) hh)
    (fun i=>blockNoise (t i) (s i) (u i) (v i) h a)
    (fun i=>measurable_blockNoise (t i) (s i) (u i) (v i) ha (zero_lt_one.trans hh))
    (fun i=>blocked_arm_resampling (C i) (μ i) (t i) (s i) (hC i) (hs i) ha (hA i) (huv i) hh) f hf

end MultiplicativeConvolutions.BlockedSpareResampling
