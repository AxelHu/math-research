import ConditionalPowers.OriginalReturnRestricted
import ConditionalPowers.OriginalReturnSetTheorem

/-! The actual variational family and the compact-image approximants
needed in the set passage. The scalar score stands for the invariant
rank-plus-projected-dimension minimum in the cited formula. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnCarrier OriginalCountablePlanes OriginalPlaneSetPassage
open OriginalReturnClass

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable (S : Sources F)

omit [FiniteDimensional ℝ F] in
theorem approximants {O : Set F} (ou : IsOpen O) (hit : (S.X ∩ O).Nonempty)
    {G : F → Y} (mg : Measurable G) (an : AnalyticOnNhd ℝ G O)
    (price : S.Family S.labels → ℝ) {t : ℝ}
    (supremum : IsLUB (price '' {B | S.Admissible B}) t)
    {k : ℕ} (data : ∀ w : S.Tuple, S.Fits S.labels O w → ∀ B, S.Admissible B →
      SectionData (unit (B.realized w).member) O G k (price B)) :
    ∃ w : S.Tuple, S.Fits S.labels O w ∧ ∃ B : ℕ → S.Family S.labels,
      (∀ n, S.Admissible (B n)) ∧ Monotone (price ∘ B) ∧
      Tendsto (price ∘ B) atTop (𝓝 t) ∧
      ∀ n, let R := ((B n).realized w).member
           let μ := (unit R).law O G
           let C := range (G ∘ placed R)
           IsCompact C ∧ C ⊆ G '' (S.X ∩ O) ∧ IsProbabilityMeasure μ ∧
             (∀ᵐ x ∂μ, x ∈ C) ∧ FibreMeasure.exactLocal μ (price (B n)) := by
  obtain ⟨w,hw⟩ := S.place S.labels ou hit
  obtain ⟨B,hB,mono,lim⟩ := sequence supremum
  refine ⟨w,hw,B,hB,mono,lim,?_⟩
  intro n
  obtain ⟨hc,hs,hp,hm,he,_⟩ := compact_law (B n) hw ou mg an (data w hw _ (hB n))
  exact ⟨hc,hs,hp,hm,he⟩

variable [StandardBorelSpace Y] [HasBesicovitchCovering Y]
  [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]

theorem restricted_sets
    {k m a n j : ℕ} (hk : 0 < k) (basis : Module.Basis (Fin m) ℝ Y)
    {f : (Fin a → Y) → (Fin n → Y) → Fin j → ℝ} (order : OriginalOrderedEdges.Order a k f)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (hit : (S.X ∩ O).Nonempty)
    {G : F → Y} (mg : Measurable G) (an : AnalyticOnNhd ℝ G O)
    (price : S.Family S.labels → ℝ) {t : ℝ} (big : (k : ℝ) < t)
    (supremum : IsLUB (price '' {B | S.Admissible B}) t)
    (localBox : ∀ K : Set F, IsCompact K → K ⊆ O →
      BoxProducts.coversAtMost (G '' (S.X ∩ K)) ⟨t,(Nat.cast_nonneg k).trans big.le⟩)
    (data : ∀ w : S.Tuple, S.Fits S.labels O w → ∀ B, S.Admissible B →
      SectionData (unit (B.realized w).member) O G k (price B)) :
    let Y₀ := G '' (S.X ∩ O)
    let P := {p ∈ OriginalGraphSetPass.tuples a Y₀ |
      Injective p ∧ OriginalGraphSetPass.SetLaw Y₀ t (f p)}
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n Y₀) = ENNReal.ofReal (n*t)) ∧
    OriginalFamilyApplications.Total k m (OriginalGenericRank.value G O) t
      (SetLaw Y₀ (ENNReal.ofReal (t-k))) ∧
    dimH P = ENNReal.ofReal (a*t) ∧ P.Nonempty :=
  S.sets S.labels hk basis order ou conn hit mg an S.Admissible price big supremum localBox data

end ConditionalPowers.OriginalReturnProducts.Sources
