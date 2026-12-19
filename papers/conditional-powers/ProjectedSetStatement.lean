import ConditionalPowers.ProjectedSetConclusion

/-! Set projection theorem, with the two dimension bounds separated. -/

noncomputable section
namespace ConditionalPowers.ProjectedSetStatement
open MeasureTheory Filter Topology Set
open scoped ENNReal
open ProjectedSetInputs

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z]

def imageAssertion {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [mY : MeasurableSpace Y] [bY : BorelSpace Y]
    (k : ℕ) (S : Set Z) (P : Z →L[ℝ] Y) : Prop :=
  0 < volume (P '' S) ∧
  essSup (fun y => dimH {z ∈ S | P z = y}) (volume.restrict (P '' S)) = dimH S-k

def projected (k : ℕ) (S : Set Z) (K : Submodule ℝ Z) : Prop :=
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  imageAssertion (mY:=borel K) (bY:=⟨rfl⟩) k S K.orthogonalProjection

def schubert (k : ℕ) (p : Submodule ℝ Z × ℕ) : Set (Z →L[ℝ] Z) :=
  {P | (∃ K : Submodule ℝ Z, Module.finrank ℝ K = k ∧ P = K.starProjection) ∧
    Module.finrank ℝ (P.comp p.1.subtypeL).range ≤ p.2}

variable [MeasurableSpace Z] [BorelSpace Z] [HasBesicovitchCovering Z] [StandardBorelSpace Z]

/-- The approximating models can have different product factorizations
and dimension tests. They have common maximal derivative rank q+k.
The same projected planes work for positive volume and for the
Lebesgue essential supremum over the actual projected set. -/
theorem projections_of_sets {m k q : ℕ} {S : Set Z} {t : ℝ}
    (hk : 0 < k) (hkt : (k : ℝ) < t) (hs : dimH S = ENNReal.ofReal t)
    (basis : Module.Basis (Fin m) ℝ Z)
    (frostman : ∀ K : Set (TubeGridLabels.E (k*(m-k))), MeasurableSet K →
      ((k*(m-k)-q : ℕ) : ℝ≥0∞) < dimH K →
      ∃ ν : Measure (TubeGridLabels.E (k*(m-k))), IsProbabilityMeasure ν ∧
        (∀ᵐ a ∂ν, a ∈ K) ∧ ∃ c γ : ℝ, 0 < γ ∧ ∀ a r, 0 < r → r ≤ 1 →
          ν.real (Metric.ball a r) ≤ c*r^(((k*(m-k)-q : ℕ) : ℝ)+γ))
    {u : ℕ → ℝ} (lim : Tendsto u atTop (𝓝 t))
    (models : ∀ n, (k : ℝ) < u n → Nonempty (Input k q S (u n))) :
    let Fail := {P : Z →L[ℝ] Z | ∃ K : Submodule ℝ Z,
      Module.finrank ℝ K = k ∧ K.starProjection = P ∧ ¬ projected k S K}
    let b := k*(m-k)
    let d := b+k-⌈t⌉₊
    t ≤ ((q+k : ℕ) : ℝ) ∧
    dimH Fail ≤ (d : ℝ≥0∞) ∧
    (∃ B : Set (Z →L[ℝ] Z), Fail ⊆ B ∧ MeasurableSet B ∧ dimH B ≤ (d : ℝ≥0∞)) ∧
    ∃ (D : Set (Submodule ℝ Z × ℕ)) (R : Set (Z →L[ℝ] Z)),
      let Bad := ⋃ p ∈ D, schubert k p
      D.Countable ∧ (∀ p ∈ D, dimH (schubert k p) ≤ (d : ℝ≥0∞)) ∧
      dimH Bad ≤ (d : ℝ≥0∞) ∧ MeasurableSet R ∧ dimH R ≤ ((b-q : ℕ) : ℝ≥0∞) ∧
      dimH (Bad ∪ R) ≤ (d : ℝ≥0∞) ∧ Fail ⊆ Bad ∪ R ∧
      ∀ K : Submodule ℝ Z, Module.finrank ℝ K = k →
        K.starProjection ∉ Bad ∪ R → projected k S K := by
  classical
  intro Fail b d
  obtain ⟨ht,⟨D,R,hc,hb,hm,hr,law⟩,hf⟩ :=
    ProjectedSetConclusion.set_projections hk hkt hs basis frostman lim models
  have heach := SchubertReadout.each hb
  refine ⟨ht,hf,OriginalExceptionalHull.exists_hull Fail d hf,D,R,hc,heach,hb,hm,hr,?_,?_,law⟩
  · have hceil : ⌈t⌉₊ ≤ q+k := Nat.ceil_le.mpr ht
    rw [dimH_union]
    exact max_le hb (hr.trans (Nat.cast_le.mpr (by dsimp [d,b]; omega)))
  · rintro _ ⟨K,hK,rfl,hfail⟩
    exact of_not_not (mt (law K hK) hfail)

#print axioms projections_of_sets
end ConditionalPowers.ProjectedSetStatement
