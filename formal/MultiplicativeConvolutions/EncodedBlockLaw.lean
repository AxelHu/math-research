import MultiplicativeConvolutions.BlockedAffineCoding

/-! Blocked similarities encode exactly the same original law.
Their signed clock durations retain a uniform positive lower bound. -/
noncomputable section
namespace MultiplicativeConvolutions.EncodedBlockLaw
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.OriginalBlockAlphabet
open MultiplicativeConvolutions.BlockedAffineCoding

variable {m h : ℕ} [NeZero m] {E : Set ℝ}

def encodedBlockMeasure (h : ℕ) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    Measure (Fin (Fintype.card (Fin h→Fin m))) :=
  (Measure.pi (fun _ : Fin h=>μ)).map (blockEquiv m h)

instance (h : ℕ) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (encodedBlockMeasure h μ) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

omit [NeZero m] in
theorem encodedBlocks_law (hh : 0<h) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    (law μ).map (encodedBlocks (h:=h))=law (encodedBlockMeasure h μ) := by
  let T (x : ℕ→Fin h→Fin m) (j : ℕ) := blockEquiv m h (x j)
  have hT : Measurable T := measurable_pi_lambda _ (fun j=>
    (measurable_of_countable (blockEquiv m h)).comp (measurable_pi_apply j))
  have hComp : encodedBlocks (h:=h) = T ∘ originalBlocks := rfl
  rw [hComp,←Measure.map_map hT measurable_originalBlocks,originalBlocks_law hh]
  exact Measure.infinitePi_map_pi _ (fun _=>measurable_of_countable (blockEquiv m h))

theorem blocked_rawLaw (C : CodingData E m) (hh : 0<h) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    rawLaw (blockedCoding C hh) (encodedBlockMeasure h μ)=rawLaw C μ := by
  have he : Measurable (encodedBlocks (m:=m) (h:=h)) := by
    apply measurable_pi_lambda
    intro i
    have h1 : Measurable (fun w : ℕ→Fin m=>originalBlocks (h:=h) w i) :=
      (measurable_pi_apply i).comp measurable_originalBlocks
    exact (measurable_of_countable (blockEquiv m h)).comp h1
  calc
    _ = ((law μ).map (encodedBlocks (h:=h))).map (blockedCoding C hh).code :=
      congrArg (fun Q : Measure (ℕ→Fin (Fintype.card (Fin h→Fin m)))=>Q.map (blockedCoding C hh).code)
        (encodedBlocks_law hh μ).symm
    _ = (law μ).map ((blockedCoding C hh).code ∘ encodedBlocks) :=
      Measure.map_map (blockedCoding C hh).code_measurable he
    _ = _ := congrArg (fun f=>(law μ).map f) (funext (blocked_code C hh))

def blockSlope (s : Fin m→ℝ) (w : Fin h→Fin m) : ℝ := prefixSlope s (extendBlock w) h

def blockShift (C : CodingData E m) (w : Fin h→Fin m) : ℝ := wordMap C.S h (extendBlock w) 0

theorem blockSlope_ne_zero (s : Fin m→ℝ) (hs : ∀ j,0< |s j|) (w : Fin h→Fin m) :
    0< |blockSlope s w| := by
  apply abs_pos.mpr
  unfold blockSlope prefixSlope
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>abs_ne_zero.mp (hs (extendBlock w j)).ne')

theorem block_clock_lower (s : Fin m→ℝ) (hs : ∀ j,0< |s j|)
    {a : ℝ} (hA : ∀ j,a≤clockDuration s j) (w : Fin h→Fin m) :
    (h:ℝ)*a ≤ -Real.log |blockSlope s w| := by
  rw [blockSlope,prefix_abs_slope s hs,Real.log_exp,neg_neg]
  exact elapsed_lower (clockDuration s) hA (extendBlock w) h

end MultiplicativeConvolutions.EncodedBlockLaw
