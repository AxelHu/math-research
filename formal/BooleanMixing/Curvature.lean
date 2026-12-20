import BooleanMixing.Arch

/-! Integration of the tent expansion with the curvature of one polynomial. -/

noncomputable section
namespace BooleanMixing

open Set Filter MeasureTheory

def cosWeight (k i : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1/2, bend k y * greenWeight i y

theorem green_continuous (i : ℕ) : Continuous (greenWeight i) :=
  (wave_continuous i).div_const _

theorem cosWeight_pos (k i : ℕ) : 0 < cosWeight k i := by
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1/2)
    ((bend_continuous k).mul (green_continuous i)).continuousOn
  · intro x hx
    exact mul_nonneg (bend_nonneg _ _ hx.2) (green_nonneg _ _)
  · let y : ℝ := 1 / (4*((i : ℝ)+1))
    have hy : 0 < y := by unfold y; positivity
    have hh : y < 1/2 := by
      unfold y
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) i]
    refine ⟨y, ⟨hy.le, hh.le⟩, mul_pos (bend_pos _ _ hh) ?_⟩
    have he : frequency i * y = Real.pi / 2 := by
      unfold frequency y
      field_simp
      ring
    rw [greenWeight, wave, he, Real.cos_pi_div_two]
    positivity

theorem green_bound (i : ℕ) (y : ℝ) :
    ‖greenWeight i y‖ ≤ (1 / (((i+1 : ℕ) : ℝ)^2)) * (2 / Real.pi^2) := by
  rw [greenWeight, norm_div, Real.norm_eq_abs (((i : ℝ)+1)^2 * Real.pi^2),
    abs_of_pos (by positivity : 0 < ((i : ℝ)+1)^2 * Real.pi^2), Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 2 / (((i : ℝ)+1)^2 * Real.pi^2) :=
      div_le_div_of_nonneg_right (wave_bound i y) (by positivity)
    _ = _ := by rw [div_mul_eq_div_div]; ring

theorem bend_integrate (k : ℕ) (u : ℕ → ℝ) (hu : ∀ i, ‖u i‖ ≤ 2)
    (g : ℝ → ℝ) (hg : ∀ y ∈ Icc (0 : ℝ) (1/2),
        HasSum (fun i => greenWeight i y * u i) (g y)) :
    HasSum (fun i => cosWeight k i * u i)
      (∫ y in (0 : ℝ)..1/2, bend k y * g y) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (1/2))
  let F := fun (i : ℕ) (y : ℝ) => bend k y * greenWeight i y * u i
  have hm (i : ℕ) : AEStronglyMeasurable (F i) μ :=
    (((bend_continuous k).mul (green_continuous i)).mul continuous_const).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    (bend_continuous k).continuousOn
  let A := fun i : ℕ => (1 / (((i+1 : ℕ) : ℝ)^2)) * (C * (2 / Real.pi^2) * 2)
  let bound := fun (i : ℕ) (_ : ℝ) => A i
  have hb : Summable A := ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable).mul_right _
  have hmem : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) (1/2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1/2))]
      with y hy
    exact ⟨hy.1.le, hy.2⟩
  have hbound (i : ℕ) : ∀ᵐ y ∂μ, ‖F i y‖ ≤ bound i y := by
    filter_upwards [hmem] with y hy
    dsimp only [F, bound, A]
    rw [norm_mul, norm_mul]
    have hc := hC y hy
    have hc' := (norm_nonneg _).trans hc
    calc
      _ ≤ C * (1 / (((i+1 : ℕ) : ℝ)^2) * (2 / Real.pi^2)) * 2 := by
        exact mul_le_mul (mul_le_mul hc (green_bound i y) (norm_nonneg _) hc')
          (hu i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ∀ᵐ y ∂μ, Summable (fun i => bound i y) :=
    Eventually.of_forall (fun _ => hb)
  have hint : Integrable (fun y => ∑' i, bound i y) μ :=
    integrableOn_const (s := Ioc (0 : ℝ) (1/2)) (μ := volume)
      (C := ∑' i, A i) measure_Ioc_lt_top.ne
  have hlim : ∀ᵐ y ∂μ, HasSum (fun i => F i y) (bend k y * g y) := by
    filter_upwards [hmem] with y hy
    simpa only [F, mul_assoc] using (hg y hy).mul_left (bend k y)
  have h := hasSum_integral_of_dominated_convergence bound hm hbound hsum hint hlim
  have hi (i : ℕ) : cosWeight k i * u i = ∫ y, F i y ∂μ := by
    unfold cosWeight
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (MeasureTheory.integral_mul_const (μ := μ) (u i)
      (fun y => bend k y * greenWeight i y)).symm
  simp_rw [hi]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact h

theorem cosWeight_mass (k : ℕ) : HasSum (cosWeight k) 1 := by
  have h (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1/2)) :
      HasSum (fun i => greenWeight i y * 1) (y*(1-y)) := by
    simpa only [mul_one] using green_sum (x := y) ⟨hy.1, by linarith [hy.2]⟩
  simpa only [mul_one, bend_mass] using
    bend_integrate k (fun _ => 1) (by intro; norm_num) (fun y => y*(1-y)) h

theorem arch_cosine (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun i => cosWeight (2*m) i * wave i x) (arch (2*m) x) := by
  rw [← bend_tent m hx]
  exact bend_integrate (2*m) (fun i => wave i x) (fun i => wave_bound i x)
    (tent x) (fun _ hy => green_tent hx hy)

end BooleanMixing
