import RotatingProducts.Chart

/-! Transfer both witnesses to the same diagonal scales, starting from
comparability of products and keeping all constants independent of the
actual diagonal entries. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {C : ℝ} {X Y : Chart 𝕜 n}

/-- Compare every leading product, without logarithms or division. -/
def Comparable (X Y : Chart 𝕜 n) (C : ℝ) : Prop :=
  ∀ l, l ≤ n → X.mass l ≤ C * Y.mass l ∧ Y.mass l ≤ C * X.mass l

theorem Comparable.symm (h : Comparable X Y C) : Comparable Y X C :=
  fun l hl => (h l hl).symm

theorem Comparable.scale (h : Comparable X Y C) (hc : 0 ≤ C) (i : Fin n) :
    X.scale i ≤ C ^ 2 * Y.scale i := by
  have a := (h (i.val + 1) i.isLt).1
  have b := (h i.val i.isLt.le).2
  rw [X.mass_step, Y.mass_step, ← mul_assoc C] at a
  apply le_of_mul_le_mul_right _ (X.mass_pos i.val)
  calc
    _ ≤ C * Y.scale i * Y.mass i.val := a
    _ ≤ C * Y.scale i * (C * X.mass i.val) :=
      mul_le_mul_of_nonneg_left b (mul_nonneg hc (Y.scale_pos _).le)
    _ = _ := by ring

theorem Comparable.tuple (h : Comparable X Y C) (hc : 1 ≤ C)
    (k i : Fin n) (I : Row n k.val) :
    X.scale i * (∏ t, X.scale (I t)) ≤ (C ^ 2) ^ n * (Y.scale i * ∏ t, Y.scale (I t)) := by
  have hc0 := zero_le_one.trans hc
  have hi : 0 ≤ C ^ 2 * Y.scale i := mul_nonneg (sq_nonneg C) (Y.scale_pos _).le
  calc
    _ ≤ (C ^ 2 * Y.scale i) * (∏ t, C ^ 2 * Y.scale (I t)) :=
      mul_le_mul (h.scale hc0 i)
        (prod_le_prod (fun t _ => (X.scale_pos _).le) (fun t _ => h.scale hc0 _))
        (prod_nonneg fun t _ => (X.scale_pos _).le) hi
    _ = (C ^ 2) ^ (k.val + 1) * (Y.scale i * ∏ t, Y.scale (I t)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_pow₀ hc) k.isLt)
      (mul_nonneg (Y.scale_pos _).le (prod_nonneg fun t _ => (Y.scale_pos _).le))

theorem ScaledBound.enlarge {s : Fin n → ℝ} {D : ℝ} {k : Fin n}
    {w : ArrayOf 𝕜 n k.val} (h : ScaledBound s C k w)
    (hs : ∀ i, 0 < s i) (hle : C ≤ D) : ScaledBound s D k w := by
  refine ⟨h.distinct, ?_⟩
  intro i I
  exact (h.bound _ _).trans (mul_le_mul_of_nonneg_right hle
    (mul_nonneg (hs _).le (prod_nonneg fun t _ => (hs _).le)))

theorem ScaledBound.transport {D : ℝ} {k : Fin n} {w : ArrayOf 𝕜 n k.val}
    (h : ScaledBound Y.scale D k w) (comp : Comparable X Y C) (hc : 1 ≤ C)
    (hd : 0 ≤ D) :
    ScaledBound X.scale (C * D * (C ^ 2) ^ n) k w := by
  refine ⟨h.distinct, ?_⟩
  intro i I
  have hc0 := zero_le_one.trans hc
  have ha := (comp (k.val + 1) k.isLt).1
  rw [X.mass_cut, Y.mass_cut] at ha
  calc
    _ ≤ ‖w i I‖ * (C * (Y.scale k * ∏ j ∈ Iio k, Y.scale j)) :=
      mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    _ = C * (‖w i I‖ * (Y.scale k * ∏ j ∈ Iio k, Y.scale j)) := mul_left_comm _ _ _
    _ ≤ C * (D * (Y.scale i * ∏ t, Y.scale (I t))) :=
      mul_le_mul_of_nonneg_left (h.bound _ _) hc0
    _ ≤ C * (D * ((C ^ 2) ^ n * (X.scale i * ∏ t, X.scale (I t)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (comp.symm.tuple hc k i I) hd) hc0
    _ = _ := by ring

/-- A bound large enough for all diagonal coordinate changes. -/
def workingCost (n : ℕ) (C : ℝ) :=
  max (max C ((n : ℝ) * (C * C)))
    (max (testCost n C) (C * testCost n C * (C ^ 2) ^ n))

/-- The inverse image bounds are on the full matrices. The test imposes
no relation between witnesses at different cuts. -/
def CommonOutputs (X Y : Chart 𝕜 n) (C : ℝ) : Prop :=
  ∀ k, (∃ j, k < j) → Gap X.scale C k →
    ∃ v : Exterior 𝕜 n k.val, (∃ i I, 1 ≤ ‖exteriorEntry v 1 i I‖) ∧
      X.InverseTest C k v ∧ Y.InverseTest C k v

theorem compare_bases (hc : 1 ≤ C) (hX : X.Bounded C) (hY : Y.Bounded C)
    (comp : Comparable X Y C) (out : CommonOutputs X Y C) :
    Comparison X.scale (workingCost n C) (X.Q' * Y.Q : Square 𝕜 n)
      (Y.Q' * X.Q : Square 𝕜 n) := by
  have hc0 := zero_le_one.trans hc
  have hC : C ≤ workingCost n C := le_max_of_le_left (le_max_left ..)
  have hB : (n : ℝ) * (C * C) ≤ workingCost n C := le_max_of_le_left (le_max_right ..)
  refine ⟨hc.trans hC, X.scale_pos, X.order, ?_, ?_, ?_, ?_⟩
  · intro i j
    have he : (X.Q' * Y.Q) * (Y.Q' * X.Q) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc X.Q', Y.qq', mul_one, X.q'q]
    rw [← Matrix.one_apply (α := 𝕜) (i := i) (j := j), ← he]
    rfl
  · exact fun i j => (hY.Q'.mul hX.Q hc0 i j).trans hB
  · exact fun i j => (hX.Q'.mul hY.Q hc0 i j).trans hB
  intro k hk hgap
  have weak : Gap X.scale C k := fun j hj =>
    (mul_le_mul_of_nonneg_right hC (X.scale_pos j).le).trans_lt (hgap j hj)
  obtain ⟨v, hv, hvX, hvY⟩ := out k hk weak
  obtain ⟨c, hp, hw⟩ := exterior_pivot hc0 hX.Q X.qq' v hv
  refine ⟨exteriorEntry (c • v) X.Q', ?_, ?_, exterior_no_repeat _ _, exterior_move _ _, hw⟩
  · exact (Chart.normalized hc0 hX hvX hp).enlarge X.scale_pos
      (le_max_of_le_right (le_max_left ..))
  · rw [← exterior_product, Matrix.mul_assoc, X.qq', mul_one]
    exact ((Chart.normalized hc0 hY hvY hp).transport comp hc (testCost_nonneg hc0)).enlarge
      X.scale_pos (le_max_of_le_right (le_max_right ..))

end RotatingProducts
