import DerivativeDecay.Normalization

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} (R : T.Regular s A L e)

/-- A directional separation test at one anchor, uniform over the
unit annulus of the representation. -/
def Detects (T : Block X J E) (Q : Set X) (gap : ℝ) : Prop :=
  ∃ x ∈ Q, ∀ q : E, 1 / 2 ≤ ‖q‖ → ‖q‖ ≤ 1 →
    ∃ y ∈ Q, ∃ j k, gap < ‖T.relative x y j q - T.relative x y k q‖

namespace Regular

include R

theorem local_loss (C : Cone s A h F) {Q : Set X}
    (diam : ∀ x ∈ Q, ∀ y ∈ Q, s.d x y ≤ 1)
    {a η : ℝ} (ha : 0 ≤ a) (he : η ≤ 1 / 2)
    (hp : ∀ y ∈ Q, ∀ j, 2 * η ≤ T.p y j * a ^ 2)
    (ht : T.Detects Q (4 * a + 4 * (5 * e) * (1 + a))) :
    ∃ y ∈ Q, ‖T.twist F y‖ ≤ (1 - η) * T.rms h y := by
  obtain ⟨x, hx, ht⟩ := ht
  let r : Q → Row J E := fun y => T.row C.pos C.bound y.val
  let P : ∀ y : Q, Comparison (r ⟨x, hx⟩) (r y) (5 * e) :=
    fun y => R.comparison C x y.val (diam x hx _ y.property)
  have test : ∀ q : E, 1 / 2 ≤ ‖q‖ → ‖q‖ ≤ 1 →
      ∃ y : Q, ∃ j k, 4 * a + 4 * (5 * e) * (1 + a) <
        ‖(P y).U j q - (P y).U k q‖ := by
    intro q hl hu
    obtain ⟨y, hy, j, k, hsep⟩ := ht q hl hu
    exact ⟨⟨y, hy⟩, j, k, hsep⟩
  obtain ⟨y, hy⟩ := loss_on_parent r ⟨x, hx⟩ P
    (by linarith [R.small.1]) ha he (fun y j => hp y y.property j) test
  unfold r at hy
  rw [T.norm_mean, div_le_iff₀ (T.rms_pos C.pos y)] at hy
  exact ⟨y, y.property, hy⟩

/-- A whole neighbourhood inherits half the loss. -/
theorem nearby_loss (C : Cone s A h F) {x y : X} {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hx : ‖T.twist F x‖ ≤ (1 - η) * T.rms h x)
    (hd : s.d x y ≤ 1) (hc : (4 + 6 * (L + 3)) * s.d x y ≤ η / 2) :
    ‖T.twist F y‖ ≤ (1 - η / 2) * T.rms h y := by
  let d := s.d x y
  let U := T.rms h x
  let V := T.rms h y
  have hd' : 0 ≤ d := s.nn x y
  have hv : 0 < V := T.rms_pos C.pos y
  have hu : U ≤ (1 + 4 * d) * V :=
    (R.rms_ratio C x y hd).trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_le_of_le_one_left hd' R.small.2]) hv.le)
  have hu' : U ≤ 5 * V := hu.trans
    (mul_le_mul_of_nonneg_right (by change d ≤ 1 at hd; linarith) hv.le)
  have hs : ‖T.twist F x‖ ≤ (1 - η + 4 * d) * V := by
    refine hx.trans ((mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hη.2)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hη.1 hd']) hv.le
  have hl := R.lip
  have hdif : ‖T.twist F y - T.twist F x‖ ≤ (L + 3) * d * (6 * V) := by
    rw [norm_sub_rev]
    exact (R.twist_osc C x y hd).trans (mul_le_mul_of_nonneg_left
      (show U + V ≤ 6 * V by linarith) (by positivity))
  have hb : (4 + 6 * (L + 3)) * d * V ≤ η / 2 * V :=
    mul_le_mul_of_nonneg_right hc hv.le
  change ‖T.twist F y‖ ≤ (1 - η / 2) * V
  linarith only [hs, hdif, hb, norm_le_norm_sub_add (T.twist F y) (T.twist F x)]

end Regular

end Block

end
end DerivativeDecay
