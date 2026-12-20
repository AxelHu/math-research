import DependentRotations.WeakPoint
import DependentRotations.WeakLaw
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Passing from a contractive coordinate in L² to an actual test

The representatives at the identity are specified pointwise. No value
of an L² equivalence class at a single point is ever used as a functional.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory

variable {G U : Type*} [MeasurableSpace G] {μ : Measure G}

theorem lp_sum_rep (s : Finset U) (p : U → ℝ)
    {z : U → Lp ℝ 2 μ} {f : U → G → ℝ} (hz : ∀ i, ⇑(z i) =ᵐ[μ] f i) :
    ⇑(∑ i ∈ s, p i • z i) =ᵐ[μ] fun g => ∑ i ∈ s, p i • f i g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    filter_upwards [Lp.coeFn_add (p i • z i) (∑ j ∈ s, p j • z j),
      Lp.coeFn_smul (p i) (z i), hz i, ih] with g ha hb hc hd
    simp only [Pi.add_apply, Pi.smul_apply] at ha hb
    rw [ha, hb, hc, hd]

theorem lp_square_rep {z : Lp ℝ 2 μ} {f : G → ℝ} (hz : ⇑z =ᵐ[μ] f) :
    Integrable (fun g => ‖f g‖^2) μ ∧ ∫ g, ‖f g‖^2 ∂μ = ‖z‖^2 := by
  have h : (fun g => inner ℝ (z g) (z g)) =ᵐ[μ] fun g => ‖f g‖^2 := by
    filter_upwards [hz] with g hg
    rw [real_inner_self_eq_norm_sq, hg]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) z z).congr h, ?_⟩
  rw [← integral_congr_ae h, ← L2.inner_def, real_inner_self_eq_norm_sq]

variable [Fintype U]

def meanTest (p : U → ℝ) (f : U → G → ℝ) (g : G) : ℝ :=
  ∑ i, p i • f i g

omit [MeasurableSpace G] in
theorem Weights.modulus {p : U → ℝ} (hp : Weights p)
    {e g : G} {f : U → G → ℝ} {D : ℝ}
    (hf : ∀ i, ‖f i e - f i g‖ ≤ D) : ‖meanTest p f e - meanTest p f g‖ ≤ D := by
  rw [meanTest, meanTest, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * D := by
      refine sum_le_sum ?_
      intro i _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs (p i), abs_of_nonneg (hp.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hp.nonneg i)
    _ = _ := by rw [← sum_mul, hp.total, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : U → E ≃ₗᵢ[ℝ] E} {x : E} {f : U → G → ℝ}

theorem test_coordinate (p : U → ℝ) (J : E →L[ℝ] Lp ℝ 2 μ)
    (hJ : ∀ y, ‖J y‖ ≤ ‖y‖) (he : ∀ i, ⇑(J ((T i).symm x)) =ᵐ[μ] f i) :
    Integrable (fun g => ‖meanTest p f g‖^2) μ ∧
      ∫ g, ‖meanTest p f g‖^2 ∂μ ≤ ‖adjMean p T x‖^2 := by
  have hre : ⇑(J (adjMean p T x)) =ᵐ[μ] meanTest p f := by
    rw [adjMean, map_sum]
    simp only [map_smul]
    exact lp_sum_rep univ p he
  obtain ⟨hi, hu⟩ := lp_square_rep hre
  exact ⟨hi, hu.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hJ _) _)⟩

variable [Group G] [MeasurableMul G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} [Fintype ι] {d : G → G → ℝ} {F : G → ι → ℝ} {C : ℝ}

theorem BoxChart.test_bound (h : BoxChart d F C) (hd : ∀ g h, d g (g*h) = d 1 h)
    {s L : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L) (hm : MeasurableSet (closedBall d 1 (1/s)))
    {p : U → ℝ} (hp : Weights p) (J : E →L[ℝ] Lp ℝ 2 μ)
    (hJ : ∀ y, ‖J y‖ ≤ ‖y‖) (he : ∀ i, ⇑(J ((T i).symm x)) =ᵐ[μ] f i)
    (hl : ∀ i g, ‖f i 1 - f i g‖ ≤ d 1 g * L) :
    ‖meanTest p f 1‖ ≤ L/s + Real.sqrt (((2*C+3)*s)^Fintype.card ι) *
      ‖adjMean p T x‖ := by
  obtain ⟨hi, hu⟩ := test_coordinate p J hJ he
  exact h.value_bound hd hs hL (norm_nonneg _) hm hi hu
    (fun g => hp.modulus (fun i => hl i g))

end DependentRotations.Mixing
