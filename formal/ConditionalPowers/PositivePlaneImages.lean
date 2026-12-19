import ConditionalPowers.ProjectionLawFromInputs

/-! Passing from piecewise regular densities on actual planes to
positive projected outer volume on all sets of positive outer mass. -/
noncomputable section
namespace ConditionalPowers.PositivePlaneImages
open MeasureTheory Set PhysicalBandDensity OriginalProjectedPieces
open ProjectionExceptionalSet
open scoped ENNReal

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

section Target
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mY : MeasurableSpace Y] [bY : BorelSpace Y]

def projects (ρ : Measure Z) (P : Z →L[ℝ] Y) : Prop :=
  ρ.map P ≪ volume ∧ ∀ S : Set Z, 0 < ρ S → 0 < volume (P '' S)

def projectedVolume (P : Z →L[ℝ] Y) (S : Set Z) : ℝ≥0∞ :=
  volume (P '' S)

omit [FiniteDimensional ℝ Z] in
/-- Every positive-mass set works at once, with no measurability
assumption on the set or its projection. -/
theorem of_regular_sum (ρ : Measure Z) (P : Z →L[ℝ] Y)
    {ι : Type*} [Countable ι] (ν : ι → Measure Y)
    (hsum : ρ.map P = Measure.sum ν) (hreg : ∀ i, Regular (ν i)) :
    projects ρ P := by
  have hac : ρ.map P ≪ volume := by
    rw [hsum]
    apply Measure.absolutelyContinuous_sum_left
    intro i
    obtain ⟨f,hf,_⟩ := hreg i
    rw [hf]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hac,?_⟩
  intro S hS
  have h := hS.trans_le (Measure.le_map_apply_image P.continuous.measurable.aemeasurable S)
  exact pos_iff_ne_zero.mpr fun hz => h.ne' (hac hz)

end Target

def good (ρ : Measure Z) (K : Submodule ℝ Z) : Prop :=
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  projects (mY:=borel K) (bY:=⟨rfl⟩) ρ K.orthogonalProjection

def planeVolume (K : Submodule ℝ Z) (S : Set Z) : ℝ≥0∞ :=
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  projectedVolume (mY:=borel K) (bY:=⟨rfl⟩) K.orthogonalProjection S

omit [BorelSpace Z] in
theorem positive {ρ : Measure Z} {K : Submodule ℝ Z} (h : good ρ K)
    {S : Set Z} (hS : 0 < ρ S) : 0 < planeVolume K S :=
  h.2 S hS

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z]

/-- An actual orthogonal plane law gives positive projected volume.
The cylinder and conditional-dimension data are exactly those of the
orthogonal measure theorem. -/
theorem of_plane_law {J S : Type*} [MeasurableSpace S] {I : J → Type*}
    [∀ j, Countable (I j)] {ν : Measure X} [IsFiniteMeasure ν]
    {G : X → Z} {A : S → Z} {w : ∀ j, I j → Measure S} {d s : ℝ}
    {K : Submodule ℝ Z} (h : PlaneLaw I ν G A w d s K) :
    good (ν.map G) K := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨j,hsum,hreg⟩ := h.1
  exact of_regular_sum (mY:=borel K) (bY:=⟨rfl⟩) (ν.map G)
    K.orthogonalProjection _ hsum hreg

omit [BorelSpace Z] [MetricSpace X] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] in
theorem source_positive {ν : Measure X} {G : X → Z} (mG : Measurable G)
    {K : Submodule ℝ Z} (h : good (ν.map G) K)
    {A : Set X} (hA : 0 < ν A) : 0 < planeVolume K (G '' A) :=
  positive h (hA.trans_le (Measure.le_map_apply_image mG.aemeasurable A))

omit [BorelSpace Z] [StandardBorelSpace Z] in
/-- For the integer-rounded bound a single witness dimension above the
previous integer suffices. It need not equal the dimension of the set. -/
theorem rounded {ρ : Measure Z} {S : Set Z} (hS : 0 < ρ S) {k b : ℕ} {t : ℝ}
    (hd : dimH (exceptional k (good ρ)) ≤ ((b+k-⌈t⌉₊ : ℕ) : ℝ≥0∞))
    {a : ℝ} (ha : (⌈a⌉₊ : ℝ)-1 < t) :
    dimH {P : Z →L[ℝ] Z | ∃ K : Submodule ℝ Z,
      Module.finrank ℝ K = k ∧ K.starProjection = P ∧ planeVolume K S = 0} ≤
      ((b+k-⌈a⌉₊ : ℕ) : ℝ≥0∞) := by
  have hc : ⌈a⌉₊ ≤ ⌈t⌉₊ := by
    have hi : (⌈a⌉₊ : ℝ) < (⌈t⌉₊ : ℝ)+1 := by linarith [Nat.le_ceil t]
    exact Nat.le_of_lt_succ (by exact_mod_cast hi)
  apply le_trans _ (hd.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left hc _)))
  apply dimH_mono
  rintro _ ⟨K,hK,rfl,zero⟩
  exact ⟨K,hK,rfl,fun h => (positive h hS).ne' zero⟩

end ConditionalPowers.PositivePlaneImages
