import ConditionalPowers.OriginalAnalyticRankTests
import ConditionalPowers.OriginalGlobalProjection

/-! Combining the Schubert bound and the Borel remainder in the
projector gap metric. -/
noncomputable section
namespace ConditionalPowers.ProjectionExceptionalSet
open Set MeasureTheory
open scoped ENNReal

variable {X Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Test the hypothesis on the whole source. The restricted differential
rank is bounded by the rank in the ambient space. -/
theorem image_bound {G : X → Z} {U : Set X} {r : ℕ}
    (upper : ∀ y ∈ U, Module.finrank ℝ (fderiv ℝ G y).range ≤ r)
    {ι : Type*} {V : ι → Submodule ℝ X} {h : ι → ℝ} {t : ℝ}
    {whole : ι} (hw : h whole = 0)
    (source : ∀ i, ∃ x ∈ U, t ≤ OriginalAnalyticRankTests.rankOn G (V i) x + h i) :
    t ≤ (r : ℝ) := by
  obtain ⟨x,hx,hx'⟩ := source whole
  rw [hw,add_zero] at hx'
  apply hx'.trans
  apply Nat.cast_le.mpr
  apply le_trans _ (upper x hx)
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  exact ⟨v.val,rfl⟩

/-- The actual set of projectors violating the stated conclusion. -/
def exceptional (k : ℕ) (Good : Submodule ℝ Z → Prop) : Set (Z →L[ℝ] Z) :=
  {P | ∃ K : Submodule ℝ Z, Module.finrank ℝ K = k ∧ K.starProjection = P ∧ ¬Good K}

theorem combined {k q b : ℕ} {t : ℝ} (ht : t ≤ ((q+k : ℕ) : ℝ))
    {Bad R : Set (Z →L[ℝ] Z)}
    (hd : dimH Bad ≤ ((b-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞))
    (hr : dimH R ≤ ((b-q : ℕ) : ℝ≥0∞))
    {Good : Submodule ℝ Z → Prop}
    (law : ∀ K : Submodule ℝ Z, Module.finrank ℝ K = k →
      K.starProjection ∉ Bad ∪ R → Good K) :
    dimH (Bad ∪ R) ≤ ((b-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) ∧
      dimH (exceptional k Good) ≤ ((b-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) := by
  have hceil : ⌈t⌉₊ ≤ q+k := Nat.ceil_le.mpr ht
  have cover : exceptional k Good ⊆ Bad ∪ R := by
    rintro _ ⟨K,hK,rfl,hbad⟩
    exact of_not_not fun ho => hbad (law K hK ho)
  have h : dimH (Bad ∪ R) ≤ ((b-(⌈t⌉₊-k) : ℕ) : ℝ≥0∞) := by
    rw [dimH_union]
    exact max_le hd (hr.trans (Nat.cast_le.mpr (by omega)))
  exact ⟨h,(dimH_mono cover).trans h⟩

end ConditionalPowers.ProjectionExceptionalSet
