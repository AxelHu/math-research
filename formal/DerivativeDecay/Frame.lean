import DerivativeDecay.Transfer

/-!
# Detecting a loss with derivatives at a simplex

The generators can, for example, be one dilation and the skew coordinate
matrices in a fixed Casimir eigenspace. The displacements of the nodes
are expressed in the same coordinates as the derivative. Bounds on
two changes of basis enter only through the coefficient sum.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Block

variable {Y K V : Type*} [Fintype Y] [Fintype K]
  [AddCommGroup V] [Module ℝ V]

/-- All rows of the linear test are independent of the current iterate. -/
structure LinearTests (T : Block X J E) (Q : Set X) (Y K V : Type*)
    [Fintype Y] [Fintype K] [AddCommGroup V] [Module ℝ V] (B C : ℝ) where
  anchor : X
  point : Y → X
  base : J
  mem : anchor ∈ Q
  inside : ∀ y, point y ∈ Q
  fixed : ∀ y, T.M (point y) base = T.M anchor base
  displacement : Y → V
  derivative : J → V →ₗ[ℝ] (E →ₗ[ℝ] E)
  generators : K → E →ₗ[ℝ] E
  directions : K → J → V
  coefficients : K → J → Y → ℝ
  expand : ∀ i j, directions i j = ∑ y, coefficients i j y • displacement y
  cost : ∀ i, (∑ j, ∑ y, |coefficients i j y|) ≤ C
  recover : ∀ i (q : E), generators i q = ∑ j, derivative j (directions i j) q
  energy : ∀ q : E, B ^ 2 * ‖q‖ ^ 2 ≤ ∑ i, ‖generators i q‖ ^ 2

structure Frame (T : Block X J E) (Q : Set X) (Y K V : Type*)
    [Fintype Y] [Fintype K] [AddCommGroup V] [Module ℝ V] (B C r : ℝ)
    extends T.LinearTests Q Y K V B C where
  taylor : ∀ y j (q : E), ‖q‖ ≤ 1 →
    ‖T.relative anchor (point y) j q - q - derivative j (displacement y) q‖ ≤ r

variable {T : Block X J E} {Q : Set X} {B C r g : ℝ}

namespace Frame

variable (D : T.Frame Q Y K V B C r)

omit [Nonempty J] in
theorem anchor_action (y : Y) (q : E) :
    T.relative D.anchor (D.point y) D.base q = q := by
  change T.M (D.point y) D.base ((T.M D.anchor D.base).symm q) = q
  rw [D.fixed, LinearIsometryEquiv.apply_symm_apply]

omit [Nonempty J] in
theorem recover_bound {q : E} (i : K) (hg : 0 ≤ g)
    (h : ∀ j y, ‖D.derivative j (D.displacement y) q‖ ≤ g) :
    ‖D.generators i q‖ ≤ C * g := by
  rw [D.recover]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (D.cost i) hg))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [D.expand, map_sum, LinearMap.sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j y) (abs_nonneg _)

omit [Nonempty J] in
theorem detects (D : T.Frame Q Y K V B C r)
    (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hbudget : (Fintype.card K : ℝ) * (C * (g + r)) ^ 2 < B ^ 2 / 4) :
    T.Detects Q g := by
  refine ⟨D.anchor, D.mem, ?_⟩
  intro q hq hq'
  by_contra! h
  have near (j : J) (y : Y) : ‖D.derivative j (D.displacement y) q‖ ≤ g + r := by
    have hu := h (D.point y) (D.inside y) j D.base
    rw [D.anchor_action] at hu
    have ht := D.taylor y j q hq'
    rw [norm_sub_rev] at ht
    have htri := norm_le_norm_sub_add (D.derivative j (D.displacement y) q)
      (T.relative D.anchor (D.point y) j q - q)
    linarith only [hu, ht, htri]
  have upper : (∑ i, ‖D.generators i q‖ ^ 2) ≤
      (Fintype.card K : ℝ) * (C * (g + r)) ^ 2 := by
    have hsum : (∑ i, ‖D.generators i q‖ ^ 2) ≤
        ∑ _i : K, (C * (g + r)) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (D.recover_bound i (add_nonneg hg hr) near) 2
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  have lower : B ^ 2 / 4 ≤ B ^ 2 * ‖q‖ ^ 2 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  exact (not_le.mpr hbudget) (lower.trans ((D.energy q).trans upper))

end Frame

end Block

end
end DerivativeDecay
