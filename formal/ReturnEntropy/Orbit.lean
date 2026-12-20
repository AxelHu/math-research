import ReturnEntropy.Dyadic

/-! Passing from a single finite square to an invariant law requires
no mixing hypothesis and no choice of a generic point. -/
noncomputable section
namespace ReturnEntropy

open Real MeasureTheory Filter
open scoped Topology

def visit (p q N : ℕ) (ij : Fin N × Fin N) (x : UnitAddCircle) :=
  ((p ^ ij.1.val) * (q ^ ij.2.val)) • x

def orbitMean (p q N : ℕ) (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :=
  (∑ ij : Fin N × Fin N, f (visit p q N ij x)) / (N : ℝ)^2

def far (n : ℝ) : UnitAddCircle → ℝ :=
  {x : UnitAddCircle | exp (-n) ≤ ‖x‖}.indicator 1

def squareLaw (p q : ℕ) (σ γ C : ℝ) : Prop :=
  ∀ (x : UnitAddCircle) (N : ℕ), 0 < N → ∀ n : ℝ, 1 ≤ n →
    orbitMean p q N (far n) x ≤
      C * n^σ * orbitMean p q N (fun y => ‖y‖^2) x + C * (n/N)^γ

variable {p q N : ℕ} {μ : Measure UnitAddCircle}

theorem invariant_power (hp : Invariant p μ) (i : ℕ) :
    Invariant (p^i) μ := by
  induction i with
  | zero =>
    simpa [Invariant] using (MeasurePreserving.id μ)
  | succ i ih =>
    unfold Invariant at *
    simpa only [Function.comp_def, ← mul_smul, pow_succ] using ih.comp hp

theorem visit_preserves (hp : Invariant p μ) (hq : Invariant q μ)
    (ij : Fin N × Fin N) : MeasurePreserving (visit p q N ij) μ μ := by
  have h := invariant_power hp ij.1.val
  have g := invariant_power hq ij.2.val
  unfold Invariant at h g
  simpa only [visit, Function.comp_def, ← mul_smul] using h.comp g

theorem orbit_integral (hp : Invariant p μ) (hq : Invariant q μ)
    (hn : 0 < N) {f : UnitAddCircle → ℝ} (hf : Integrable f μ) :
    Integrable (orbitMean p q N f) μ ∧
    (∫ x, orbitMean p q N f x ∂μ) = ∫ x, f x ∂μ := by
  have integ (ij : Fin N × Fin N) (_ : ij ∈ Finset.univ) :
      Integrable (fun x => f (visit p q N ij x)) μ :=
    (visit_preserves hp hq ij).integrable_comp_of_integrable hf
  have eq (ij : Fin N × Fin N) : (∫ x, f (visit p q N ij x) ∂μ) = ∫ x, f x ∂μ := by
    have h := visit_preserves hp hq ij
    rw [← integral_map h.measurable.aemeasurable
      (by rw [h.map_eq]; exact hf.aestronglyMeasurable), h.map_eq]
  constructor
  · exact (integrable_finset_sum Finset.univ integ).div_const _
  · unfold orbitMean
    rw [integral_div, integral_finset_sum Finset.univ integ]
    simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
    field_simp

theorem concentration_of_square {σ γ C : ℝ} (hg : 0 < γ)
    (estimate : squareLaw p q σ γ C) :
    ConcentrationPrinciple p q σ C := by
  intro ν _ hp hq n hn
  have ms : MeasurableSet {x : UnitAddCircle | exp (-n) ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have it : Integrable (far n) ν := (integrable_const (1:ℝ)).indicator ms
  have im : Integrable (fun x : UnitAddCircle => ‖x‖^2) ν :=
    (continuous_norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let main := C * n^σ * (∫ x, ‖x‖ ^ 2 ∂ν)
  have step (m : ℕ) (hm : 0 < m) :
      ν.real {x | exp (-n) ≤ ‖x‖} ≤ main + C * (n/m)^γ := by
    obtain ⟨h1, h2⟩ := orbit_integral hp hq hm it
    obtain ⟨h3, h4⟩ := orbit_integral hp hq hm im
    have h := integral_mono h1 ((h3.const_mul (C * n^σ)).add
      (integrable_const (C * (n/m)^γ))) (fun x => estimate x m hm n hn)
    simp only [Pi.add_apply] at h
    rw [h2, integral_add (h3.const_mul _) (integrable_const _), integral_const_mul, h4,
      integral_const, probReal_univ, one_smul] at h
    unfold far at h
    rw [integral_indicator_one ms] at h
    exact h
  have lim : Tendsto (fun m : ℕ => n / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun a => by
      obtain ⟨m, h⟩ := exists_nat_ge a
      exact eventually_atTop.mpr ⟨m, fun i hi => h.trans (Nat.cast_le.mpr hi)⟩))
  have small : Tendsto (fun m : ℕ => main + C * (n/m)^γ) atTop (𝓝 main) := by
    simpa only [Real.zero_rpow hg.ne', mul_zero, add_zero] using
      ((lim.rpow_const (Or.inr hg.le)).const_mul C).const_add main
  exact ge_of_tendsto small (eventually_atTop.2 ⟨1, fun m hm => step m hm⟩)

end ReturnEntropy
