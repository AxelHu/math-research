import ConditionalPowers.OriginalReturnPieces

/-! Set applications from raw original blocks. In the cited variational
formula the predicate specifies the admissible rotation groups and the
score is the minimum over invariant tests. Neither a sequence of
approximating laws nor their placement or support relations are inputs. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnCarrier OriginalCountablePlanes OriginalPlaneSetPassage

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable {S : Sources F} {χ : S.Labels}

omit [FiniteDimensional ℝ F] in
theorem compact_law (B : S.Family χ) {w : S.Tuple} {O : Set F} (hw : S.Fits χ O w)
    (ou : IsOpen O) {G : F → Y} (mg : Measurable G) (an : AnalyticOnNhd ℝ G O)
    {k : ℕ} {d : ℝ} (D : SectionData (unit (B.realized w).member) O G k d) :
    let R := (B.realized w).member
    let μ := (unit R).law O G
    let C := range (G ∘ placed R)
    IsCompact C ∧ C ⊆ G '' (S.X ∩ O) ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ C) ∧ FibreMeasure.exactLocal μ d ∧
      ENNReal.ofReal d ≤ dimH (G '' (S.X ∩ O)) := by
  intro R μ C
  have a := actual R ou mg an (fun z => (B.in_original w hw z).2)
  letI : IsProbabilityMeasure μ := a.2.1
  have ed : FibreMeasure.exactLocal μ d := by
    unfold μ
    rw [(unit R).law_eq ou mg]
    change FibreMeasure.exactLocal ((1 : ℝ≥0∞) • (unit R).raw O G) _
    rw [one_smul]
    exact D.observed
  have sub : C ⊆ G '' (S.X ∩ O) := B.image_inside w hw G
  exact ⟨a.1,sub,a.2.1,a.2.2,ed,
    (OriginalReturnDimensions.mass μ C a.2.2 ed).trans (dimH_mono sub)⟩

variable [StandardBorelSpace Y] [HasBesicovitchCovering Y]
  [MeasurableSpace (Y →L[ℝ] Y)] [BorelSpace (Y →L[ℝ] Y)]

theorem sets (S : Sources F) (χ : S.Labels)
    {k m a n j : ℕ} (hk : 0 < k) (basis : Module.Basis (Fin m) ℝ Y)
    {f : (Fin a → Y) → (Fin n → Y) → Fin j → ℝ} (order : OriginalOrderedEdges.Order a k f)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O) (hit : (S.X ∩ O).Nonempty)
    {G : F → Y} (mg : Measurable G) (an : AnalyticOnNhd ℝ G O)
    (good : S.Family χ → Prop) (price : S.Family χ → ℝ)
    {t : ℝ} (big : (k : ℝ) < t)
    (supremum : IsLUB (price '' {B | good B}) t)
    (localBox : ∀ K : Set F, IsCompact K → K ⊆ O →
      BoxProducts.coversAtMost (G '' (S.X ∩ K)) ⟨t,(Nat.cast_nonneg k).trans big.le⟩)
    (data : ∀ w : S.Tuple, S.Fits χ O w → ∀ B, good B →
      SectionData (unit (B.realized w).member) O G k (price B)) :
    let Y₀ := G '' (S.X ∩ O)
    let P := {p ∈ OriginalGraphSetPass.tuples a Y₀ |
      Injective p ∧ OriginalGraphSetPass.SetLaw Y₀ t (f p)}
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n Y₀) = ENNReal.ofReal (n*t)) ∧
    OriginalFamilyApplications.Total k m (OriginalGenericRank.value G O) t
      (SetLaw Y₀ (ENNReal.ofReal (t-k))) ∧
    dimH P = ENNReal.ofReal (a*t) ∧ P.Nonempty := by
  obtain ⟨w,hw⟩ := S.place χ ou hit
  obtain ⟨B,hB,_,lim⟩ := sequence supremum
  obtain ⟨P,he,_,box⟩ := S.pieces ou an.continuousOn localBox
  exact OriginalBareApplications.sets hk basis order (fun l => (B l).realized w)
    ou conn (hit.mono inter_subset_right) mg an (G '' (S.X ∩ O))
    (fun l z => ((B l).in_original w hw z).2)
    (fun l z => ⟨_,(B l).in_original w hw z,rfl⟩)
    (price ∘ B) lim big P he.subset box (fun l => data w hw _ (hB l))

end ConditionalPowers.OriginalReturnProducts.Sources
