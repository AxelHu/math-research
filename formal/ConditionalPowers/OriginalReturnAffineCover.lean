import ConditionalPowers.OriginalReturnPlane
import ConditionalPowers.BallCover

/-! Affine maps satisfy the plane covering premise unconditionally.
The count is uniform in the direction, the translate and the depth,
including zero-dimensional image planes. -/

noncomputable section
open Set Real Metric
open scoped Classical NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources

theorem ball_budget {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    {d k D : ℕ} (hk : d ≤ k) (hD : d ≤ D) :
    (1+2*(2*R)/exp (-t))^d ≤ exp (t*k + D*log (1+4*R)) := by
  have base : 0 < 1+4*R := by positivity
  have h : 0 ≤ log (1+4*R) := log_nonneg (by linarith)
  rw [exp_neg,div_inv_eq_mul]
  calc
    _ ≤ (exp t * (1+4*R))^d :=
      pow_le_pow_left₀ (by positivity) (by linarith [one_le_exp_iff.mpr ht]) d
    _ = exp (d*(t+log (1+4*R))) := by rw [exp_nat_mul,exp_add,exp_log base]
    _ ≤ _ := exp_le_exp.mpr (by
      have a : (d : ℝ) ≤ k := by exact_mod_cast hk
      have b : (d : ℝ) ≤ D := by exact_mod_cast hD
      linarith [mul_le_mul_of_nonneg_left a ht,mul_le_mul_of_nonneg_right b h])

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

theorem normalized_ball_cover (R : ℝ) (hR : 0 ≤ R) (r : ℝ≥0) (hr : 0 < r) :
    ∃ C : Finset Y, closedBall (0 : Y) R ⊆ ⋃ y ∈ C, closedBall y r ∧
      (C.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1+2*R/r)^Module.finrank ℝ Y) := by
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  exact BallCover.finite_ball_cover 0 R hR r hr

theorem translate_cover (W : Submodule ℝ Y) (y : Y) {R t : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t) {k : ℕ} (hk : Module.finrank ℝ W ≤ k) :
    ∃ n : ℕ, ∃ z : Fin n → Y,
      (n : ℝ) ≤ exp (t*k + Module.finrank ℝ Y*log (1+4*R)) ∧
      ∀ x : Y, x-y ∈ W → ‖x-y‖ ≤ 2*R → ∃ j, dist x (z j) ≤ exp (-t) := by
  let r : ℝ≥0 := ⟨exp (-t),(exp_pos _).le⟩
  obtain ⟨C,cover,card⟩ :=
    normalized_ball_cover (Y := ↥W) (2*R) (by positivity) r
      (show 0 < r from exp_pos _)
  let τ := Fintype.equivFin ↥C
  refine ⟨Fintype.card ↥C,fun j => ((τ.symm j).val : Y)+y,?_,?_⟩
  · rw [Fintype.card_coe]
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) card
    rw [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans (ball_budget hR ht hk (Submodule.finrank_le _))
  · intro x hx h
    let w : W := ⟨x-y,hx⟩
    have hw : w ∈ closedBall (0 : W) (2*R) := by
      apply mem_closedBall.mpr
      change dist (x-y) (0 : Y) ≤ 2*R
      rwa [dist_zero_right]
    obtain ⟨q,hq,hclose⟩ := mem_iUnion₂.mp (cover hw)
    refine ⟨τ ⟨q,hq⟩,?_⟩
    simp only [τ.symm_apply_apply]
    rw [dist_eq_norm,add_comm (q : Y) y,←sub_sub]
    have close : dist (x-y) (q : Y) ≤ exp (-t) := mem_closedBall.mp hclose
    rwa [dist_eq_norm] at close

end ConditionalPowers.OriginalReturnProducts.Sources
