import MultiplicativeConvolutions.SparePairLaw

/-! The original one-arm code law equals the law obtained by sampling
the canonical address and adding the true spare translation using
independent fair coins. The joint code-and-calendar law is preserved
whenever the revealed labels do not distinguish the two letters. -/
noncomputable section
namespace MultiplicativeConvolutions.SpareLawResampling
open Set MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.ActualSpareSeriesSplit
open MultiplicativeConvolutions.SparePairLaw
open MultiplicativeConvolutions.GlobalAnalyticSublevel

variable {m : ℕ} {E : Set ℝ}

theorem canon_slope_eq (s : Fin m→ℝ) (a b i : Fin m) (h : s a=s b) :
    s (canon a b i)=s i := by
  by_cases h₁ : i=a
  · simp [canon,h₁]
  by_cases h₂ : i=b
  · simp [canon,h₂,h]
  simp [canon,h₁,h₂]

theorem altern_slope_eq (s : Fin m→ℝ) (a b i : Fin m) (h : s a=s b) :
    s (altern a b i)=s i := by
  by_cases h₁ : i=a
  · simp [altern,h₁,h]
  by_cases h₂ : i=b
  · simp [altern,h₂]
  simp [altern,h₁,h₂]

theorem altern_translation_eq (t : Fin m→ℝ) (a b i : Fin m) :
    t (altern a b i)=t (canon a b i)+(if i=a∨i=b then t b-t a else 0) := by
  by_cases h : i=a∨i=b <;> simp [canon,altern,h]

theorem actual_spare_pair_disintegration (C : CodingData E m) (t s : Fin m→ℝ)
    (hf : ∀ i z,(C.S i).map z=t i+s i*z)
    (hs : ∀ i,0< |s i|) {ℓ : ℝ} (hℓ0 : 0<ℓ) (hℓ : ∀ i,ℓ≤clockDuration s i)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a b : Fin m) (hab : a≠b) (hProb : μ {a}=μ {b}) (hSlope : s a=s b) :
    rawLaw C μ = ((law μ).prod (law fair)).map
      (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>
        C.code (fun j=>canon a b (p.1 j))+sparseSeries
          (sparseWeights s p.1 (t b-t a) {j | p.1 j=a∨p.1 j=b}) p.2) := by
  classical
  let P := (law μ).prod (law fair)
  let U (p : (ℕ→Fin m)×(ℕ→Fin 2)) := pickedWord (canon a b) (altern a b) p.1 p.2
  have hU : Measurable U := measurable_pick_pair a b
  have hPair : P.map U=law μ := pickedWord_law μ a b hab hProb
  have H (p : (ℕ→Fin m)×(ℕ→Fin 2)) :
      C.code (U p)=C.code (fun j=>canon a b (p.1 j))+sparseSeries
        (sparseWeights s p.1 (t b-t a) {j | p.1 j=a∨p.1 j=b}) p.2 :=
    code_exact_spare_split C t s hf hs hℓ0 hℓ (canon a b) (altern a b) {i | i=a∨i=b} (t b-t a)
      (fun i=>canon_slope_eq s a b i hSlope) (fun i=>altern_slope_eq s a b i hSlope)
      (altern_translation_eq t a b) p.1 p.2
  calc
    rawLaw C μ = (P.map U).map C.code := congrArg (fun p : Measure (ℕ→Fin m)=>p.map C.code) hPair.symm
    _ = P.map (C.code ∘ U) := Measure.map_map C.code_measurable hU
    _ = _ := congrArg (fun f=>P.map f) (funext H)

end MultiplicativeConvolutions.SpareLawResampling
