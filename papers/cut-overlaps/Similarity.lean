import CutOverlaps

/-!
# Similarities in arbitrary finite dimension

The source hypotheses are shift-invariance, positive one-letter probabilities,
and absolute continuity of the independent splice with respect to the original
law. Theorem 1.3.1 uses the affine span of the full attractor.
The statements for zero rotation entropy apply in any ambient space. All logarithms in Lean are in bits,
so the ratio of the product rate to the Lyapunov exponent is unchanged.
-/

noncomputable section
open Filter Topology Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode Module
open scoped Classical RealInnerProductSpace

namespace SimilarityCheck

variable {A K : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype K]

def maps (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (i : A) : Function.End (Space K) := fun x => b i + ρ i • U i x

def quotient (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (T : Submodule ℝ (Space K)) (i : A) : Function.End (Space K ⧸ T) :=
  fun z => T.mkQ (maps ρ U b i (T.mkQ_surjective z).choose)

def preserves (U : A → Module.End ℝ (Space K)) (T : Submodule ℝ (Space K)) :=
  ∀ i, T.map (U i) = T

def point (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K) (w : Path A) :=
  limUnder atTop (fun n => multiply (maps ρ U b) n w 0)

def exponent (ρ : A → ℝ) (μ : Measure (Path A)) :=
  ∫ w, -Real.log (ρ (w 0)) / Real.log 2 ∂μ

def Geometry (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (p : Process A) (d R : Submodule ℝ (Space K) → ℝ) : Prop :=
  let Y := point ρ U b
  let μ := p.law.map Y
  (∀ w x, Tendsto (fun n => multiply (maps ρ U b) n w x) atTop (𝓝 (Y w))) ∧
  Measurable Y ∧ 0 < exponent ρ p.law ∧
  Ball.Hausdorff μ (d ⊥) ∧ R ⊤ = 0 ∧
  Tendsto (fun n : ℕ => entropyOf p (productLabel (maps ρ U b) n) / (n:ℝ))
    atTop (𝓝 (R ⊥)) ∧
  ∀ T, preserves U T →
    (∀ i x, quotient ρ U b T i (T.mkQ x) = T.mkQ (b i + ρ i • U i x)) ∧
    Tendsto (fun n : ℕ => entropyOf p (productLabel (quotient ρ U b T) n) / (n:ℝ))
      atTop (𝓝 (R T)) ∧
    Ball.Hausdorff (μ.map Tᗮ.starProjection) (d T) ∧
    (∀ᵐ z ∂μ.map Tᗮ.starProjection,
      Ball.Hausdorff (condDistrib id Tᗮ.starProjection μ z) (d ⊥ - d T))

def Scores (U : A → Module.End ℝ (Space K)) (χ : ℝ)
    (R : Submodule ℝ (Space K) → ℝ) (T : Submodule ℝ (Space K)) : Set ℝ :=
  {y | ∃ W, T ≤ W ∧ preserves U W ∧
    (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) + R W / χ = y}

def Formula (U : A → Module.End ℝ (Space K)) (χ : ℝ)
    (d R : Submodule ℝ (Space K) → ℝ) : Prop :=
  ∀ T, preserves U T → IsLeast (Scores U χ R T) (d T)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Formula.ambient {U : A → Module.End ℝ (Space K)} {χ : ℝ}
    {d R : Submodule ℝ (Space K) → ℝ} (h : Formula U χ d R) :
    IsLeast {y | ∃ W, preserves U W ∧ (finrank ℝ W : ℝ) + R W / χ = y} (d ⊥) := by
  have inv : preserves U ⊥ := fun _ => Submodule.map_bot _
  simpa only [Scores,bot_le,true_and,finrank_bot,Nat.cast_zero,sub_zero] using h ⊥ inv

def Endpoint (U : A → Module.End ℝ (Space K)) (χ : ℝ)
    (d R : Submodule ℝ (Space K) → ℝ) : Prop :=
  ∀ T, preserves U T →
    (∀ W, T < W → preserves U W → d T < (finrank ℝ W : ℝ) - finrank ℝ T + d W) →
    R T ≤ d T * χ

section Link

variable {ρ : A → ℝ} {U : A → Module.End ℝ (Space K)}
    (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) (iso : ∀ i x, ‖U i x‖ = ‖x‖)
    (p : Process A) (b : A → Space K)

private theorem geometry :
    let s := RatioMark.maps ρ U pos small iso
    Report s b p → fibres s b p →
    Geometry ρ U b p (projected s b p) (fun T => rateOf (induced s b T) p) := by
  intro s h f
  refine ⟨h.tends,h.measurable,h.positive,h.whole,h.top,?_,?_⟩
  · dsimp only
    rw [h.bottom]
    exact rate_limit (maps ρ U b) p
  intro T inv
  have v := (inv_iff pos small iso T).mpr inv
  exact ⟨on_cosets pos small iso inv,h.rates T v,h.quotient T v,f T v⟩

private theorem score_eq (T : Submodule ℝ (Space K)) :
    let s := RatioMark.maps ρ U pos small iso
    Scores U (exponent ρ p.law) (fun W => rateOf (induced s b W) p) T =
      scores s b p T := by
  intro s
  ext y
  constructor
  · rintro ⟨W,le,w,rfl⟩
    exact ⟨W,le,(inv_iff pos small iso W).mpr w,rfl⟩
  rintro ⟨W,le,w,rfl⟩
  exact ⟨W,le,(inv_iff pos small iso W).mp w,rfl⟩

private theorem comparison :
    let s := RatioMark.maps ρ U pos small iso
    Formula U (exponent ρ p.law) (projected s b p) (fun T => rateOf (induced s b T) p) ↔
      ordinary s b p := by
  intro s
  constructor
  · intro h T v
    rw [←score_eq pos small iso p b T]
    exact h T ((inv_iff pos small iso T).mp v)
  intro h T v
  rw [score_eq pos small iso p b T]
  exact h T ((inv_iff pos small iso T).mpr v)

private theorem endpoint_eq :
    let s := RatioMark.maps ρ U pos small iso
    Endpoint U (exponent ρ p.law) (projected s b p) (fun T => rateOf (induced s b T) p) ↔
      strictEndpoint s b p := by
  intro s
  constructor
  · intro h T v high
    exact h T ((inv_iff pos small iso T).mp v)
      (fun W lt w => high W lt ((inv_iff pos small iso W).mpr w))
  intro h T v high
  exact h T ((inv_iff pos small iso T).mpr v)
    (fun W lt w => high W lt ((inv_iff pos small iso W).mp w))

end Link

/-- Arbitrary orthogonal products, in the original ambient dimension. -/
theorem arbitrary (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) (iso : ∀ i x, ‖U i x‖ = ‖x‖)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i}) :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    ∃ d R, Geometry ρ U b p d R ∧
      (∀ T, preserves U T → d T ∈ lowerBounds (Scores U (exponent ρ μ) R T)) ∧
      (Formula U (exponent ρ μ) d R ↔ Endpoint U (exponent ρ μ) d R) := by
  intro p
  obtain ⟨report,fibres,crit⟩ := MetricCode.general pos small iso p positive b
  refine ⟨_,_,geometry pos small iso p b report fibres,?_,?_⟩
  · intro T v
    rw [score_eq pos small iso p b T]
    exact report.bounds T ((inv_iff pos small iso T).mpr v)
  exact (comparison pos small iso p b).trans
    (crit.trans (endpoint_eq pos small iso p b).symm)

/-- Theorem 1.3.1 in the affine span of the full attractor. No restriction
is imposed on the group generated by the orthogonal parts. -/
theorem spanning (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) (iso : ∀ i x, ‖U i x‖ = ‖x‖)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i})
    (span : affineSpan ℝ (Set.range (point ρ U b)) = ⊤) :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    ∃ d R, Geometry ρ U b p d R ∧ Formula U (exponent ρ μ) d R := by
  intro p
  obtain ⟨report,fibres,minima⟩ :=
    MetricCode.spanning_formula pos small iso p positive b span
  exact ⟨_,_,geometry pos small iso p b report fibres,
    (comparison pos small iso p b).mpr minima⟩

/-- The zero orthogonal entropy-rate case. Every minimum is attained. -/
theorem zero (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) (iso : ∀ i x, ‖U i x‖ = ‖x‖)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i})
    (sublinear : Tendsto (fun n : ℕ =>
      entropyOf (⟨μ,inferInstance,stat,cut⟩ : Process A) (productLabel U n) / n) atTop (𝓝 0)) :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    ∃ d R, Geometry ρ U b p d R ∧ Formula U (exponent ρ μ) d R := by
  intro p
  have zeroRate : rateOf U p = 0 := tendsto_nhds_unique (rate_limit U p) sublinear
  obtain ⟨report,fibres,minima⟩ :=
    MetricCode.zero_rotation pos small iso p positive zeroRate b
  exact ⟨_,_,geometry pos small iso p b report fibres,
    (comparison pos small iso p b).mpr minima⟩

/-- In dimensions zero, one and two the rate hypothesis is automatic. -/
theorem planar (ρ : A → ℝ) (U : A → Module.End ℝ (Space K)) (b : A → Space K)
    (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) (iso : ∀ i x, ‖U i x‖ = ‖x‖)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i})
    (low : Fintype.card K ≤ 2) :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    ∃ d R, Geometry ρ U b p d R ∧ Formula U (exponent ρ μ) d R := by
  let p : Process A := ⟨μ,inferInstance,stat,cut⟩
  apply zero ρ U b pos small iso μ stat cut positive
  have h := rate_limit U p
  rw [MetricCode.dimension_two_rate iso p low] at h
  exact h

#check planar
#print axioms planar
#check spanning
#print axioms spanning
#check arbitrary
#check zero
#print Geometry
#print Formula
#print Endpoint
#print axioms arbitrary
#print axioms zero
#print axioms Formula.ambient

end SimilarityCheck
