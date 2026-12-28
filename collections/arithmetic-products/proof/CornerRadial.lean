import CornerDifference

/-! The product of two three-digit laws. The spherical form and its
one-dimensional slope chart are both instantiated with no auxiliary
regularity hypotheses. The zero pivot has probability zero. -/
noncomputable section
namespace CornerProjection.Ratio

open Set Filter MeasureTheory Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions
open ProjectiveCharts SphericalNullCone CoordinateBallEnergy
open PrefixFrostmanMass IntegerGridMarginal BareAffineSystem OriginalRadialDirection

variable (p : Ratio)

def pair : Measure (X 1) := Measure.pi fun _ : Fin 2 => p.raw

instance : IsProbabilityMeasure p.pair := by unfold pair; infer_instance

theorem weights (j : Fin 3) : 0 < symbol 3 {j} := by
  rw [symbol, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

theorem total_information (h : 1 / 9 < p.d) :
    ((1 : ℕ) : ℝ) < ∑ _i : Fin 2, lowerDimension p.raw := by
  rw [Fin.sum_univ_two, Nat.cast_one]
  exact (p.above h).trans_le (add_le_add p.information_and_atoms.1 p.information_and_atoms.1)

/-- In fact #162 gives the spherical conclusion at every fixed center. -/
theorem radial (h : 1 / 9 < p.d) (c : X 1) :
    p.pair.map (direction c) ≪ (volume : Measure (Space 1)).toSphere :=
  every_center_surface (q := 1) (m := fun _ => 3) (fun _ => p.digit)
    (fun _ => p.step 3) (fun _ => p.contracts 3) (fun _ => symbol 3)
    (fun _ => weights) (fun _ => p.nontrivial) (p.total_information h) c

def slope (x : X 1) := x 1 / x 0

theorem slope_measurable : Measurable slope :=
  (measurable_pi_apply _).div (measurable_pi_apply _)

theorem pivot_null : p.pair {x | x 0 = 0} = 0 :=
  (measurePreserving_eval (fun _ : Fin 2 => p.raw) 0).preimage_null
    (p.information_and_atoms.2 0)

theorem slope_null_half (h : 1 / 9 < p.d) (σ : ℝ) (hσ : σ ≠ 0)
    {S : Set ℝ} (hS : volume S = 0) :
    p.pair ((slope ⁻¹' S) ∩ half 0 σ) = 0 := by
  let A : Set (Y 1) := (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' S
  have ha : volume A = 0 := (volume_preserving_funUnique (Fin 1) ℝ).preimage_null hS
  have hb : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (WithLp.ofLp ⁻¹' A) = 0 :=
    (PiLp.volume_preserving_ofLp (Fin 1)).preimage_null ha
  have ac : (p.pair.restrict (half 0 σ)).map (fun x => eucl (chart 0 x)) ≪ volume :=
    slope_all (q := 1) (m := fun _ => 3) (fun _ => p.digit)
      (fun _ => p.step 3) (fun _ => p.contracts 3) (fun _ => symbol 3)
      (fun _ => weights) (fun _ => p.nontrivial) (p.total_information h) 0 σ hσ
  have hm : p.pair.restrict (half 0 σ) (chart 0 ⁻¹' A) = 0 :=
    Measure.preimage_null_of_map_null
      ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_chart 0)).aemeasurable (ac hb)
  rw [Measure.restrict_apply' (half_open _ _).measurableSet] at hm
  have he : chart 0 ⁻¹' A = slope ⁻¹' S := by
    ext x
    change ((x 1 - 0) / (x 0 - 0) ∈ S) ↔ x 1 / x 0 ∈ S
    simp only [sub_zero]
  rwa [he] at hm

theorem slope_ac (h : 1 / 9 < p.d) : p.pair.map slope ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hzero
  rw [Measure.map_apply slope_measurable hS]
  apply measure_mono_null _ (measure_union_null
    (measure_union_null (p.slope_null_half h 1 one_ne_zero hzero)
      (p.slope_null_half h (-1) (by norm_num) hzero)) p.pivot_null)
  intro x hx
  rcases lt_trichotomy (x 0) 0 with hlt|he|hgt
  · exact Or.inl (Or.inr ⟨hx,show 0 < (-1 : ℝ) * (x 0 - 0) by linarith⟩)
  · exact Or.inr he
  · exact Or.inl (Or.inl ⟨hx,show 0 < (1 : ℝ) * (x 0 - 0) by linarith⟩)

theorem slope_collision : ∀ᵐ x ∂p.pair, slope x ∈ p.collisions := by
  have h₀ : ∀ᵐ x ∂p.pair, x 0 ≠ 0 := by
    rw [ae_iff]
    simpa using p.pivot_null
  have hF (j : Fin 2) : ∀ᵐ x ∂p.pair, x j ∈ p.F :=
    (measurePreserving_eval (fun _ : Fin 2 => p.raw) j).quasiMeasurePreserving.ae p.carries
  filter_upwards [h₀,hF 0,hF 1] with x hx ha hb
  apply (p.collision_iff _).mpr
  refine ⟨x 0,ha,hx,?_⟩
  rwa [slope, div_mul_cancel₀ _ hx]

/-- Positive length, without assuming that a quotient set contains an interval. -/
theorem collisions_positive (h : 1 / 9 < p.d) : 0 < volume p.collisions := by
  by_contra! hzero
  have hm := Measure.preimage_null_of_map_null slope_measurable.aemeasurable
    (p.slope_ac h (nonpos_iff_eq_zero.mp hzero))
  have ha : ∀ᵐ x ∂p.pair, slope x ∉ p.collisions := by
    rw [ae_iff]
    simpa using hm
  obtain ⟨x,hx,hx'⟩ := (p.slope_collision.and ha).exists
  exact hx' hx

end CornerProjection.Ratio
