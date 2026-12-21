import SmoothDissonance.Bands
import SmoothDissonance.Collisions
import Mathlib.Tactic.Linarith

/-! A grid estimate for the correlated additional coordinates.
The frequency probabilities can depend on the outer word. The
squared Fourier suprema need a single common coordinate system. -/

open Finset MeasureTheory
namespace SmoothDissonance.Joint

variable {W I Q J : Type*} [Fintype W] [Fintype I] [Fintype Q] [Fintype J]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A symmetric majorant for the Gaussian contributions of pairs of fine cells. -/
theorem schur (m : J → ℝ) (K : J → J → ℝ) {B : ℝ}
    (h0 : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hrow : ∀ i, ∑ j, K i j ≤ B) :
    ∑ i, ∑ j, K i j * (m i * m j) ≤ B * ∑ i, (m i)^2 := by
  have h : ∑ i, ∑ j, K i j * (m i)^2 ≤ B * ∑ i, (m i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have h' : ∑ i, ∑ j, K i j * (m j)^2 ≤ B * ∑ i, (m i)^2 := by
    rw [sum_comm]
    apply le_trans _ h
    apply le_of_eq
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  have hu : ∑ i, ∑ j, K i j * (m i * m j) ≤
      ∑ i, ∑ j, (K i j * (m i)^2 + K i j * (m j)^2) / 2 := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    linarith [mul_nonneg (h0 i j) (sq_nonneg (m i - m j))]
  simp only [← sum_div, sum_add_distrib] at hu
  linarith

/-- A conditional small-ball bound in each frequency cell can be used
before the first Fourier factor is averaged. No factorization of peak is used. -/
theorem averaged (w cost : W → ℝ) (p : W → X → I → ℝ)
    (peak : X → I → ℝ) (g : W → X → ℝ) {A H U F : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hmass : ∑ a, w a ≤ A)
    (hH : 0 ≤ H) (hU : 0 ≤ U) (hpeak : ∀ x i, 0 ≤ peak x i)
    (hp : ∀ a x i, p a x i ≤ U) (hg : ∀ a x, 0 ≤ g a x)
    (hdir : ∀ x, ∑ a, w a * g a x ≤ H)
    (hint : Integrable (fun x => ∑ i, peak x i) μ)
    (hgrid : (∫ x, ∑ i, peak x i ∂μ) ≤ F)
    (hmix : ∀ a, Integrable (fun x => (∑ i, peak x i) * g a x) μ)
    (hraw : ∀ a, Integrable (fun x => (∑ i, p a x i * peak x i) * g a x) μ)
    (hpl : ∀ a, (cost a)^2 ≤ ∫ x, (∑ i, p a x i * peak x i) * g a x ∂μ) :
    (∑ a, w a * cost a)^2 ≤ A * (H * U * F) := by
  refine Bands.pair w cost (fun x => ∑ i, peak x i) g (fun _ _ => U)
    hw (fun x => sum_nonneg fun i _ => hpeak x i) hg hH hU hdir
    (fun _ _ => le_rfl) hint (fun a => (hmix a).mul_const U) hmass hgrid ?_
  intro a
  apply (hpl a).trans
  apply integral_mono (hraw a) ((hmix a).mul_const U)
  intro x
  change (∑ i, p a x i * peak x i) * g a x ≤ (∑ i, peak x i) * g a x * U
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (hg a x)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_comm (peak x i)]
  exact mul_le_mul_of_nonneg_right (hp a x i) (hpeak x i)

/-- Local energies, with masses of the restricted law at fine scale and
neighbour bounds measured on the original law. -/
theorem witnesses (cost m M : Q → ℝ) (p : Q → J → ℝ) {r C F : ℝ}
    (hr : 0 ≤ r) (hF : 0 ≤ F) (hm : ∀ q, 0 ≤ m q) (hM : ∀ q, 0 ≤ M q)
    (hC : ∑ q, M q ≤ C) (hp : ∀ q i, 0 ≤ p q i)
    (hrow : ∀ q, ∑ i, p q i = m q) (hcap : ∀ q i, p q i ≤ r * M q)
    (hcost : ∀ q, (cost q)^2 ≤ F * ∑ i, (p q i)^2) :
    ∑ q, cost q ≤ Real.sqrt F * Real.sqrt (r * C * ∑ q, m q) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Collisions.unnormalized_collision_sum m M p r C hm hM hr hC hp hrow hcap)
    (Real.sqrt_nonneg F))
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  rw [← Real.sqrt_mul hF]
  exact Real.le_sqrt_of_sq_le (hcost q)

/-- For exact product measures, summing the row L² norms gives an
exact product even when the masses are not normalized. -/
theorem product (p : Q → J → ℝ) (v : W → I → ℝ) :
    ∑ q, ∑ w, Real.sqrt (∑ j, ∑ i, (p q j * v w i)^2) =
      (∑ q, Real.sqrt (∑ j, (p q j)^2)) * ∑ w, Real.sqrt (∑ i, (v w i)^2) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  have h : 0 ≤ ∑ j, (p q j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul h, sum_mul]
  simp only [mul_sum, mul_pow]

end SmoothDissonance.Joint
