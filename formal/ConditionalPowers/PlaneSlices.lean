import ConditionalPowers.PositivePlaneImages
import ConditionalPowers.OriginalPlaneSetPassage

/-! The intrinsic Euclidean volume of a target plane and the
Hausdorff dimension of its sections. -/

noncomputable section
namespace ConditionalPowers.PlaneSlices
open MeasureTheory ProbabilityTheory Set
open FibreMeasure ConditionalKernel OriginalPlaneSetPassage
open scoped ENNReal

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]

section Target
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mY : MeasurableSpace Y] [bY : BorelSpace Y]

def sectionDimension (P : Z →L[ℝ] Y) (s : Set Z) : ℝ≥0∞ :=
  essSup (fun y => dimH {z ∈ s | P z = y}) (volume : Measure Y)

/-- A measurable positive-mass subset of s suffices. The restricted
observation law sees only values for which the original conditional
assigns positive mass to that subset. -/
theorem lower {s T : Set Z} (hsub : T ⊆ s) (hT : MeasurableSet T)
    {ρ : Measure Z} [IsFiniteMeasure ρ] (hpos : 0 < ρ T)
    {P : Z →L[ℝ] Y} {d : ℝ} (h : GoodFor (mE:=mY) (bE:=bY) ρ d P) :
    0 < volume (P '' s) ∧ ENNReal.ofReal d ≤ sectionDimension (mY:=mY) (bY:=bY) P s := by
  let η := (ρ.restrict T).map P
  have mP := P.continuous.measurable
  constructor
  · have hmass := (hpos.trans_le (measure_mono hsub)).trans_le
      (Measure.le_map_apply_image mP.aemeasurable s)
    exact pos_iff_ne_zero.mpr fun hz => hmass.ne' (h.1 hz)
  have hn : η ≠ 0 :=
    (Measure.map_ne_zero_iff mP.aemeasurable).mpr (mt Measure.restrict_eq_zero.mp hpos.ne')
  have ha : η ≪ volume :=
    (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self mP)).trans h.1
  have hdim : (fun _ => ENNReal.ofReal d) ≤ᵐ[η] fun y => dimH {z ∈ s | P z = y} := by
    dsimp only [η]
    rw [map_restrict_eq_withDensity_condDistrib ρ mP hT]
    apply (ae_withDensity_iff (Kernel.measurable_coe _ hT)).mpr
    filter_upwards [h.2,ae_condDistrib_fibre ρ mP] with y hd hy hmass
    apply mass_lower (condDistrib id P ρ y) hd
    apply ne_of_gt
    refine (pos_iff_ne_zero.mpr hmass).trans_le ?_
    apply measure_mono_ae
    filter_upwards [hy] with z hz hzt
    exact ⟨hsub hzt,hz⟩
  calc
    _ = essSup (fun _ => ENNReal.ofReal d) η := (essSup_const _ hn).symm
    _ ≤ essSup (fun y => dimH {z ∈ s | P z = y}) η := essSup_mono_ae hdim
    _ ≤ _ := essSup_mono_measure ha

end Target

def height (K : Submodule ℝ Z) (s : Set Z) : ℝ≥0∞ :=
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  sectionDimension (mY:=borel K) (bY:=⟨rfl⟩) K.orthogonalProjection s

omit [StandardBorelSpace Z] in
theorem height_le (s : Set Z) {K : Submodule ℝ Z} {k : ℕ} (hk : Module.finrank ℝ K = k) :
    height K s ≤ dimH s-k := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  exact @OriginalPlaneCoarea.upper Z K _ _ _ _ _ _ _ (borel K) ⟨rfl⟩ k hk s K.orthogonalProjection
    K.orthogonalProjection.lipschitz.locallyLipschitz.locallyLipschitzOn

theorem of_inner_mass {s T : Set Z} (hsub : T ⊆ s) (hT : MeasurableSet T)
    {ρ : Measure Z} [IsFiniteMeasure ρ] (hpos : 0 < ρ T)
    {K : Submodule ℝ Z} {d : ℝ} (h : Good ρ d K) :
    0 < PositivePlaneImages.planeVolume K s ∧ ENNReal.ofReal d ≤ height K s := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  exact lower (mY:=borel K) (bY:=⟨rfl⟩) hsub hT hpos (P:=K.orthogonalProjection) h

end ConditionalPowers.PlaneSlices
