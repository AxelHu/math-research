import ConditionalPowers.OriginalReturnComputedSets

/-! The Hausdorff dimension of the set itself follows from the
restricted image law formula, without graph, section or pinned
hypotheses. The upper bound is local on compact restrictions. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnCarrier OriginalCountablePlanes OriginalPlaneSetPassage

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable {S : Sources F}
namespace Axes
variable (A : S.Axes)

theorem dimensions (exactness : A.Exact) {O : Set F} (ou : IsOpen O)
    (hit : (S.X ∩ O).Nonempty) {G : F → Y} (mg : Measurable G)
    (an : AnalyticOnNhd ℝ G O) (cover : S.PlaneCover O G)
    (observed : ∀ w : S.Tuple, S.Fits S.labels O w →
      ∀ B : S.Family S.labels, S.Admissible B →
      FibreMeasure.exactLocal ((unit (B.realized w).member).raw O G) (A.price O G B)) :
    let X := G '' (S.X ∩ O)
    let d := A.value O G
    dimH X = ENNReal.ofReal d ∧
    (∀ n : ℕ, dimH (OriginalGraphSetPass.tuples n X) = ENNReal.ofReal (n*d)) ∧
    (S.X ⊆ O → BoxProducts.coversAtMost X ⟨d,A.value_nonneg O G exactness⟩) := by
  intro X d
  obtain ⟨w,hw⟩ := S.place S.labels ou hit
  obtain ⟨B,hB,_,lim⟩ := sequence (A.value_lub O G exactness)
  obtain ⟨P,eq,_,box⟩ := S.pieces ou an.continuousOn
    (fun _ compact inside => A.local_box exactness ou compact inside an cover)
  let R := fun n => ((B n).realized w).member
  let μ := fun n => (unit (R n)).law O G
  have real (n : ℕ) := actual (R n) ou mg an (fun z => ((B n).in_original w hw z).2)
  letI : ∀ n, IsProbabilityMeasure (μ n) := fun n => (real n).2.1
  have car (n : ℕ) : ∀ᵐ x ∂μ n, x ∈ X :=
    (real n).2.2.mono fun _ hx => (B n).image_inside w hw G hx
  have ed (n : ℕ) : FibreMeasure.exactLocal (μ n) ((A.price O G ∘ B) n) := by
    unfold μ
    rw [(unit (R n)).law_eq ou mg]
    change FibreMeasure.exactLocal ((1 : ℝ≥0∞) • (unit (R n)).raw O G) _
    rw [one_smul]
    exact observed w hw (B n) (hB n)
  have nt := A.value_nonneg O G exactness
  refine ⟨OriginalReturnDimensions.original X nt P eq.subset box μ car _ lim ed,
    OriginalReturnDimensions.powers X nt P eq.subset box μ car _ lim ed,?_⟩
  intro all
  have h := A.local_box exactness ou S.compact_X all an cover
  simpa only [X,inter_eq_self_of_subset_left all,inter_self] using h

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources
