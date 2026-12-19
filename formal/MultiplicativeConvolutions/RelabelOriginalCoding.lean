import MultiplicativeConvolutions.GlobalAnalyticSublevel

/-! Recoding a source alphabet by a measurable map commutes with the
actual infinite product of independent symbols, its geometric coding
limit, and both the centered and uncentered image measures. -/
noncomputable section
namespace MultiplicativeConvolutions.RelabelOriginalCoding
open Filter Set Topology MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
variable {m N : ℕ} {E : Set ℝ}

def relabel (S : CodingData E m) (d : Fin N→Fin m) : CodingData E N where
  S j := S.S (d j)
  center := S.center
  center_mem := S.center_mem
  compact := S.compact
  β := S.β
  β_nonneg := S.β_nonneg
  β_lt_one := S.β_lt_one
  ratio_bounds j := S.ratio_bounds (d j)
  D := S.D
  diameter_bound := S.diameter_bound

theorem relabel_word (S : CodingData E m) (d : Fin N→Fin m) (n : ℕ) (w : ℕ→Fin N) (x : ℝ) :
    wordMap (relabel S d).S n w x=wordMap S.S n (d ∘ w) x := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change (S.S (d (w 0))).map (wordMap (relabel S d).S n (CompactSubsystemCoding.tail w) x)=
      (S.S (d (w 0))).map (wordMap S.S n (d ∘ CompactSubsystemCoding.tail w) x)
    rw [ih]

theorem relabel_code (S : CodingData E m) (d : Fin N→Fin m) (w : ℕ→Fin N) :
    (relabel S d).code w=S.code (d ∘ w) := by
  apply tendsto_nhds_unique ((relabel S d).prefix_tendsto w)
  simpa only [relabel_word] using S.prefix_tendsto (d ∘ w)

theorem relabel_law (ρ : Measure (Fin N)) [IsProbabilityMeasure ρ] (d : Fin N→Fin m)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (he : ρ.map d=μ) :
    (law ρ).map (fun w=>d ∘ w)=law μ := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ=>ρ) (f:=fun _=>d) (fun _=>measurable_of_countable d)
  simpa only [he] using h

theorem relabel_pushforwards (S : CodingData E m) (ρ : Measure (Fin N)) [IsProbabilityMeasure ρ] (d : Fin N→Fin m)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (he : ρ.map d=μ) :
    rawLaw (relabel S d) ρ=rawLaw S μ ∧ centeredLaw (relabel S d) ρ=centeredLaw S μ := by
  let f (w : ℕ→Fin N) := d ∘ w
  have hf : Measurable f := measurable_pi_lambda _ fun i=>(measurable_of_countable d).comp (measurable_pi_apply i)
  have hl : (law ρ).map f=law μ := relabel_law ρ d μ he
  constructor
  · change (law ρ).map (relabel S d).code=(law μ).map S.code
    rw [←hl,Measure.map_map S.code_measurable hf]
    exact congrArg (fun f=>(law ρ).map f) (funext (relabel_code S d))
  · change (law ρ).map (centeredCode (relabel S d))=(law μ).map (centeredCode S)
    rw [←hl,Measure.map_map (centeredCode_measurable S) hf]
    apply congrArg (fun f=>(law ρ).map f)
    funext w
    exact congrArg (·-S.center) (relabel_code S d w)

end MultiplicativeConvolutions.RelabelOriginalCoding
