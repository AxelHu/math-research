import CutOverlaps.HistoryPackLift
import CutOverlaps.PairLength

/-! The same linear block length pays for the image diameter,
the local logarithm radius and the total truncation error. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open GroupGain Phase
variable [Nonempty A] {q : Step.Planar f K} {L : Bool → Word A l} {b : ℕ}
    {B C δ ε : ℝ}

variable (d : Distortion.Data f K)

theorem short_period (N : ℕ) : period N ≤ 1 := by
  rw [period,tolerance_nat]
  exact pow_le_one₀ (by norm_num) (by norm_num)

omit [Nonempty A] in
theorem widths (pc : 0 < C) (pd : 0 < δ) (n A₀ : ℕ) :
    ∃ D : ℕ, ∀ N : ℕ, 0 < N → ∃ b : ℕ, A₀*(N+1) ≤ b ∧ b ≤ D*N ∧
      Curve.radius d b ≤ δ ∧ Curve.radius d b ≤ period N ∧
      (n:ℝ) * (2 * (C * Curve.radius d b)) ≤ period N := by
  let R := (n:ℝ) * (2*C)
  let M := R + δ⁻¹ + 1
  have rn : 0 ≤ R := by unfold R; positivity
  have di := inv_pos.mpr pd
  have pm : 0 < M := by unfold M; positivity
  have one : 1 ≤ M := le_add_of_nonneg_left (add_nonneg rn di.le)
  have cap : 0 < M * (diam K + 1) :=
    mul_pos pm (add_pos_of_nonneg_of_pos diam_nonneg zero_lt_one)
  obtain ⟨D,big,bound⟩ := Line.Packets.budget d.small cap A₀
  refine ⟨D*2,fun N pos => ?_⟩
  let b := D * (N+1)
  have len : b ≤ D*2*N := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have le : M * Curve.radius d b ≤ period N := by
    refine le_trans ?_ (bound N)
    rw [Curve.radius,mul_assoc,mul_comm (d.ρ ^ b)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (pow_nonneg d.small.1.le _)) pm.le
  have useful {t : ℝ} (h : t ≤ M) : t * Curve.radius d b ≤ period N :=
    (mul_le_mul_of_nonneg_right h (Curve.radius_nn d b)).trans le
  have thin := useful (show δ⁻¹ ≤ M from by unfold M; linarith only [rn])
  rw [inv_mul_le_iff₀ pd] at thin
  refine ⟨b,Nat.mul_le_mul_right _ big,len,
    thin.trans (mul_le_of_le_one_right pd.le (short_period N)),
    (one_mul _).symm.trans_le (useful one),?_⟩
  rw [← mul_assoc 2,← mul_assoc]
  exact useful (show R ≤ M from by unfold M; linarith only [di])

end CutOverlaps.History.Plane
