import ConditionalPowers.ProductProjectionSets

/-! Set projection theorem from full product sources, without separate
analytic nullity, frame, grid, or Frostman hypotheses. -/

noncomputable section
namespace ConditionalPowers.ProductProjectionStatement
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

/-- Each real threshold below t may use a different product model.
The model supplies only the original product and dimension data.
Full affine span and connectedness yield analytic nullity. -/
theorem projection_and_slicing_from_products {m k q : ℕ} {S : Set Z} {t : ℝ}
    (hk : 0 < k) (hkt : (k : ℝ) < t) (hs : dimH S ≤ ENNReal.ofReal t)
    (basis : Module.Basis (Fin m) ℝ Z)
    (models : ∀ a : ℝ, (k : ℝ) ≤ a → a < t →
      ∃ u, a < u ∧ ∃ data : Model k q S u,
        letI := data.finI
        letI := data.groupT
        letI := data.normT
        (∀ i, affineSpan ℝ (Set.range (data.code i)) = ⊤) ∧ IsPreconnected data.U) :
    let Fail := {P : Z →L[ℝ] Z | ∃ K : Submodule ℝ Z,
      Module.finrank ℝ K = k ∧ K.starProjection = P ∧ ¬ projected k S K}
    let b := k*(m-k)
    let d := b+k-⌈t⌉₊
    dimH S = ENNReal.ofReal t ∧ t ≤ ((q+k : ℕ) : ℝ) ∧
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
  obtain ⟨hdim,ht,⟨D,R,hc,hb,hm,hr,law⟩,hf⟩ :=
    ProductProjection.set_of_products hk hkt hs basis models
  have heach := SchubertReadout.each hb
  refine ⟨hdim,ht,hf,OriginalExceptionalHull.exists_hull Fail d hf,D,R,hc,heach,hb,hm,hr,?_,?_,law⟩
  · have hceil : ⌈t⌉₊ ≤ q+k := Nat.ceil_le.mpr ht
    rw [dimH_union]
    exact max_le hb (hr.trans (Nat.cast_le.mpr (by dsimp [d,b]; omega)))
  · rintro _ ⟨K,hK,rfl,hfail⟩
    exact of_not_not (mt (law K hK) hfail)

#print axioms ConditionalPowers.ProductProjection.measure_and_approximant
#print axioms projection_and_slicing_from_products
end ConditionalPowers.ProductProjectionStatement
