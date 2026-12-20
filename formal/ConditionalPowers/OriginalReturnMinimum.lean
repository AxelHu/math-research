import ConditionalPowers.OriginalReturnRankLsc

/-! Attainment of the test minimum. The only semicontinuity input
concerns the dimension of a fixed law under a varying linear map.
No compactness or rank regularity is supplied as an assumption. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Classical InnerProductSpace
namespace ConditionalPowers.OriginalReturnProducts.Sources.Axes
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation FibreMeasure

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Sources F}
  (A : S.Axes)

/-- The linear dimension function is lower semicontinuous in the
operator norm. Only its values at the tested quotients need the
exact-dimensional law identification. -/
def Regular : Prop :=
  ∀ B : S.Family S.labels, S.Admissible B → ∀ i,
    ∃ d : (Space (S.arm i) →L[ℝ] (A.J i → ℝ)) → ℝ,
      LowerSemicontinuous d ∧ ∀ V, Preserved (S.arm i) V →
        exactLocal (A.projected B i V) (d (A.Q i V))

theorem regular_exact (regular : A.Regular) : A.Exact := by
  intro B ok i V inv
  obtain ⟨d,_,law⟩ := regular B ok i
  exact ⟨_,law V inv⟩

theorem continuous_quotient (i : S.I) :
    Continuous (fun p : A.FamilyParameters => A.Q i ((A.asTest p).V i)) := by
  have h (p : A.FamilyParameters) :
      A.Q i ((A.asTest p).V i) = (A.u i).toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℝ (A.Y i)) - (p i).val).comp (A.e i).toContinuousLinearMap) := by
    unfold Q orthogonal
    rw [Submodule.starProjection_orthogonal]
    change _ = _
    unfold asTest
    rw [A.projector]
  simp_rw [h]
  fun_prop

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem test_lsc (regular : A.Regular) {B : S.Family S.labels} (ok : S.Admissible B)
    {O : Set F} (ne : O.Nonempty) (G : F → Y) :
    LowerSemicontinuous (fun p : A.FamilyParameters => A.atTest O G B (A.asTest p)) := by
  apply (A.rank_lsc ne G).add
  apply lowerSemicontinuous_sum
  intro i _
  obtain ⟨d,hd,law⟩ := regular B ok i
  have eq : (fun p : A.FamilyParameters => A.dimension B i ((A.asTest p).V i)) =
      d ∘ (fun p => A.Q i ((A.asTest p).V i)) :=
    funext fun p => A.dimension_eq B i _ (law _ ((A.asTest p).inv i))
  rw [eq]
  exact hd.comp (A.continuous_quotient i)

theorem minimum (regular : A.Regular) {B : S.Family S.labels} (ok : S.Admissible B)
    {O : Set F} (ne : O.Nonempty) (G : F → Y) :
    IsLeast (range (A.atTest O G B)) (A.price O G B) := by
  obtain ⟨p₀,_⟩ := A.asTest_onto S.whole
  obtain ⟨p,_,h⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show (univ : Set A.FamilyParameters).Nonempty from ⟨p₀,mem_univ _⟩)
    isCompact_univ ((A.test_lsc regular ok ne G).lowerSemicontinuousOn univ)
  have least : IsLeast (range (A.atTest O G B)) (A.atTest O G B (A.asTest p)) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨T,rfl⟩
    obtain ⟨q,rfl⟩ := A.asTest_onto T
    exact h (mem_univ q)
  rw [price,least.csInf_eq]
  exact least

end ConditionalPowers.OriginalReturnProducts.Sources.Axes
