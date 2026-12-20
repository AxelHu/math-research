import ConditionalPowers.GPSharpness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic

/-! Exact rank labels of the GP source for every finite real linear
observation space. -/

noncomputable section
namespace ConditionalPowers.GPLinearObservation

open Set Function Filter Topology MeasureTheory Metric GaussianPins
open OriginalGPDarkLaw FibreMeasure OriginalSharpGP

section Labels

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def label (M : X →L[ℝ] Y) : ℝ :=
  min (Module.finrank ℝ M.range : ℝ) exponent

theorem semicont : LowerSemicontinuous (label (X:=X) (Y:=Y)) := by
  intro M a h
  let n := Module.finrank ℝ M.range
  have eq (P : X →L[ℝ] Y) : P.toLinearMap.rank = (Module.finrank ℝ P.range : Cardinal) :=
    (Module.finrank_eq_rank ℝ P.range).symm
  have openSet : IsOpen {P : X →L[ℝ] Y | (n : Cardinal) ≤ P.toLinearMap.rank} :=
    isOpen_setOf_nat_le_rank n
  have here : (n : Cardinal) ≤ M.toLinearMap.rank := (eq M).symm.le
  filter_upwards [openSet.mem_nhds here] with P hP
  have hn : n ≤ Module.finrank ℝ P.range := by
    change (n : Cardinal) ≤ P.toLinearMap.rank at hP
    rw [eq] at hP
    exact_mod_cast hP
  exact h.trans_le (min_le_min (Nat.cast_le.mpr hn) le_rfl)

omit [FiniteDimensional ℝ Y] in
theorem precompose {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (M : X →L[ℝ] Y) (L : Z →L[ℝ] X) (onto : Surjective L) :
    label (M.comp L) = label M := by
  have eq : (M.comp L).range = M.range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨L x,rfl⟩
    rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := onto x
    exact ⟨z,rfl⟩
  unfold label
  rw [eq]

end Labels

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Every nonzero map with a nontrivial kernel factors through one
of the actual unit directions followed by an injective linear map. -/
theorem through_line (M : ℂ →L[ℝ] Y) (nz : M ≠ 0) (u : ℂ) (ne : u ≠ 0) (zero : M u = 0) :
    ∃ (v : Circle) (L : ℝ →L[ℝ] Y), Injective L ∧ (M : ℂ → Y) = L ∘ project v := by
  let w : Circle := ⟨(-Complex.I * u) / (‖u‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr ne)])⟩
  let v := w⁻¹
  have wu : (w : ℂ) * Complex.I = ‖u‖⁻¹ • u := by
    change (-Complex.I * u / (‖u‖ : ℂ)) * Complex.I = _
    rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv]
    calc
      _ = -(Complex.I * Complex.I) * (↑‖u‖ : ℂ)⁻¹ * u := by ring
      _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]
  have split (z : ℂ) : z =
      project v z • (w : ℂ) + ((v : ℂ) * z).im • ((w : ℂ) * Complex.I) := by
    have inv : (w : ℂ) * (v : ℂ) = 1 := by
      rw [← Circle.coe_mul,show w*v = 1 from mul_inv_cancel w,Circle.coe_one]
    rw [project,Complex.real_smul,Complex.real_smul,mul_comm (w : ℂ) Complex.I,
      ← mul_assoc,← add_mul,Complex.re_add_im,mul_comm _ (w : ℂ),← mul_assoc,inv,one_mul]
  have image (z : ℂ) : M z = project v z • M w := by
    conv_lhs => rw [split z,map_add,map_smul,map_smul,wu,map_smul,zero,smul_zero,smul_zero,add_zero]
  have mw : M w ≠ 0 := by
    intro h
    apply nz
    ext z
    rw [image,h,smul_zero]
    rfl
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (M w)
  refine ⟨v,L,?_,funext image⟩
  intro x y h
  have e : (x-y) • M w = 0 := by
    change x • M w = y • M w at h
    rw [sub_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right mw)

theorem projected (M : ℂ →L[ℝ] Y) : exactLocal (tiny.natural.map M) (label M) := by
  by_cases nz : M = 0
  · subst M
    have z : label (0 : ℂ →L[ℝ] Y) = 0 := by
      have zero_range : (0 : ℂ →L[ℝ] Y).range = ⊥ := by
        ext y
        change (∃ z : ℂ, (0 : Y) = y) ↔ y = 0
        simp [eq_comm]
      rw [label,zero_range,finrank_bot,Nat.cast_zero,
        min_eq_left (zero_le_one.trans OriginalGPDarkLaw.big.le)]
    rw [z]
    change exactLocal (tiny.natural.map (fun _ => (0 : Y))) 0
    rw [Measure.map_const,measure_univ,one_smul,exactLocal,ae_dirac_eq,Filter.eventually_pure]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have rp : 0 < r := hr
    simp [localSlope,measureReal_def,mem_ball_self rp]
  by_cases hi : Injective M
  · have e : Module.finrank ℝ M.range = 2 :=
      (LinearMap.finrank_range_of_inj (f:=M.toLinearMap) hi).trans Complex.finrank_real_complex
    have eq : label M = exponent := by
      rw [label,e,min_eq_right]
      exact_mod_cast GPSharpness.exponent_le
    obtain ⟨_,_,ha⟩ := M.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi)
    rw [eq]
    exact OriginalBiLipDimension.image _ M M.lipschitz ha OriginalGPDarkLaw.source.2
  obtain ⟨u,ne,zero⟩ : ∃ u, u ≠ (0 : ℂ) ∧ M u = 0 := by
    by_contra! h
    apply hi
    intro x y e
    by_contra neq
    exact h _ (sub_ne_zero.mpr neq) (by rw [map_sub,e,sub_self])
  have kg : 0 < Module.finrank ℝ M.ker := by
    by_contra! h
    have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hu : u ∈ M.ker := zero
    rw [e] at hu
    exact ne hu
  have rg : 0 < Module.finrank ℝ M.range := by
    by_contra! h
    have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply nz
    ext z
    have hz : M z ∈ M.range := ⟨z,rfl⟩
    rw [e] at hz
    exact hz
  have sum : Module.finrank ℝ M.range + Module.finrank ℝ M.ker = 2 :=
    M.toLinearMap.finrank_range_add_finrank_ker.trans Complex.finrank_real_complex
  have eq : label M = 1 := by
    rw [label,show Module.finrank ℝ M.range = 1 by omega,Nat.cast_one,
      min_eq_left OriginalGPDarkLaw.big.le]
  obtain ⟨v,L,inj,fac⟩ := through_line M nz u ne zero
  obtain ⟨_,_,ha⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  rw [eq,fac,← Measure.map_map L.continuous.measurable (continuous_project v).measurable]
  exact OriginalBiLipDimension.image _ L L.lipschitz ha (GPAllDirections.line v)

end ConditionalPowers.GPLinearObservation
