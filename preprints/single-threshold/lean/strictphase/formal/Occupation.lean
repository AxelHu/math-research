import BlockVariance

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

def budget (b : ℕ) (D J v : ℝ) : ℝ :=
  Real.exp D * ceiling b D J 1 / price b J v

theorem price_pos (b : ℕ) {J v : ℝ} (hJ : 0 ≤ J) (hv : 0 < v) :
    0 < price b J v := by
  unfold price
  positivity

include w

theorem actual_cost {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (s : S) :
    dec H θ s ≤ Real.exp D * dec M θ s := by
  unfold dec
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (w.correct s)).2 hθ
  linarith [mul_le_mul_of_nonneg_right hθ' w.D0]

/-- Uniform in the initial positive height and in the horizon.
    The power of θ is tracked and remains valid for arbitrarily small θ. -/
theorem occupation {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    θ^2 * P.killed H (dec H θ) n s ≤ budget b D J v := by
  have comp := P.killed_mono H (g := fun t => Real.exp D * dec M θ t)
    (fun t _ => w.actual_cost hθ.le hθ' t) n s
  rw [P.killed_smul] at comp
  have pm := price_pos b w.J0 hv
  have cap : ceiling b D J θ ≤ ceiling b D J 1 := by
    have hJ := w.J0
    have hD := w.D0
    unfold ceiling
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hθ' (by unfold margin; positivity))
  have c := (w.corrected_bound var hθ.le hθ' n s hs).trans
    ((sub_le_self _ (pot_nonneg _ _ _ _ _)).trans cap)
  unfold budget
  rw [le_div_iff₀ pm]
  calc
    _ ≤ θ^2 * (Real.exp D * P.killed H (dec M θ) n s) * price b J v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left comp (sq_nonneg _)) pm.le
    _ = Real.exp D * (price b J v * θ^2 * P.killed H (dec M θ) n s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (Real.exp_pos D).le

/-- Expected number of visits at height at most j+1 before killing. -/
theorem visit_interval {b : ℕ} {v j : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (hj : 0 ≤ j)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    P.killed H (fun t => if H t ≤ j + 1 then 1 else 0) n s ≤
      Real.exp 1 * budget b D J v * (j+1)^2 := by
  let θ := (j+1)⁻¹
  have ha : 0 < j+1 := by linarith
  have hp : 0 < θ := inv_pos.mpr ha
  have hu : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have cost (t : S) (_ : 0 < H t) :
      (if H t ≤ j+1 then 1 else 0) ≤ Real.exp 1 * dec H θ t := by
    unfold dec
    rw [← Real.exp_add]
    split
    next ht =>
      apply Real.one_le_exp_iff.mpr
      have h1 := mul_le_mul_of_nonneg_left ht hp.le
      rw [show θ * (j+1) = 1 from inv_mul_cancel₀ ha.ne'] at h1
      linarith
    next => exact (Real.exp_pos _).le
  have comp := P.killed_mono H cost n s
  rw [P.killed_smul] at comp
  have bound := w.occupation var hv hp hu n s hs
  unfold θ at bound
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at bound
  rw [mul_assoc]
  exact comp.trans (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)

end Walk

end FlagRecovery.Barrier
