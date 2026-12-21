import CutOverlaps.RotateNormals

/-! Resolve a longer row in a fixed physical cell by its remaining
suffix. The clock overshoot governs all carried labels at any depth.
Both the full observation and a rotated projection cost the same
constant, independently of the prefix and the depth. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
    (X : F → Space K) (k : ℕ) (δ : ℝ)

def reach (K : Type*) [Fintype K] (D : ℕ) := ⌈(2:ℝ)^D*extent K⌉₊
def inverseFee (K : Type*) [Fintype K] (D : ℕ) := |Natural.fee K (reach K D)|

theorem inverse_read (Y : F → Space K) (D : ℕ)
    (h : ∀ x y, dist (X x) (X y) ≤ (2:ℝ)^D * dist (Y x) (Y y)) :
    H P k X ≤ H P k Y + inverseFee K D := by
  let M := label (fun x => (Natural.grid K).cell k (X x))
  let N := label (fun x => (Natural.grid K).cell k (Y x))
  have e := Shared.signal P M (blank _) N
  rw [pair_unit] at e
  have b : entropy P Set.univ M N ≤ Natural.fee K (reach K D) := by
    apply Natural.bounded_read P (fun _ => k) X (reach K D)
    · intro x z
      simp only [Prod.mk.injEq,true_and]
      rfl
    · exact fun _ _ _ => rfl
    intro x z hz
    have g : (2:ℝ)^k * dist (Y x) (Y z) ≤ extent K :=
      (Natural.grid K).small _ _ _ (show (Natural.grid K).cell k (Y z) =
        (Natural.grid K).cell k (Y x) from hz).symm
    refine (mul_le_mul_of_nonneg_left (h x z) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans (Nat.le_ceil _)
  exact e.trans (by rw [add_comm]; exact add_le_add le_rfl (b.trans (le_abs_self _)))

theorem full_shortfall (α : ℝ) :
    α*k ≤ H P k X + shortfall P X k δ α := by
  have v : α*k - depthValue P X k δ ≤ shortfall P X k δ α := le_max_right _ _
  unfold depthValue at v
  linarith only [v,loss_nn P X k δ]

theorem axis_shortfall (α : ℝ) (u : Space K) (hu : ‖u‖ = 1) :
    (α-1+2*δ)*k ≤ H P k (fun i => project u (X i)) + shortfall P X k δ α := by
  have v : α*k - depthValue P X k δ ≤ shortfall P X k δ α := le_max_right _ _
  unfold depthValue at v
  linarith only [v,(loss_gap P X k δ).2 u hu]

theorem scale_inverse {R : RatioMark K} {t D : ℕ} (le : R.level ≤ t+D) {a b : ℝ}
    (nn : 0 ≤ a) (eq : b = (2:ℝ)^t * R.ratio * a) : a ≤ (2:ℝ)^D * b := by
  have g := R.rounded.1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) R.pos.le)
  rw [pow_add] at g
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right g nn]

theorem transfer_shortfall (α : ℝ) (Y : F → Space K) (R : RatioMark K)
    (t D : ℕ) (le : R.level ≤ t + D)
    (h : ∀ x y, Y x - Y y = (2:ℝ)^t • R.act (X x-X y)) :
    shortfall P Y k δ α ≤ shortfall P X k δ α + inverseFee K D := by
  refine shortfall_le _ _ _ _ (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_ ?_
  · have f := inverse_read P X k Y D (fun x y => scale_inverse le dist_nonneg (by
      rw [dist_eq_norm,h,norm_smul,Layout.scaled_difference,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^t),dist_eq_norm,mul_assoc]))
    linarith only [f,full_shortfall P X k δ α]
  intro u hu
  let v := R.unitaryPart.symm u
  have hv : ‖v‖ = 1 := (R.unitaryPart.symm.norm_map _).trans hu
  have g := inverse_read P (fun x => project v (X x)) k (fun y => project u (Y y)) D
    (fun x y => scale_inverse le dist_nonneg (project_distance R _ _ _ _ u t (h x y)))
  linarith only [g,axis_shortfall P X k δ α v hv]

end CutOverlaps.Dictionary.Packet
