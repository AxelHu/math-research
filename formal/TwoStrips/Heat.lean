import TwoStrips.Window

/-!
# Lifted heat equation and nonsingularity transfer

The finite heat triangle is used twice on scalar linear combinations
of its translates. This avoids any separability or diagonalizability
hypothesis and avoids needing the entries of a Pascal matrix.
-/

open Matrix

namespace TwoStrips
noncomputable section

abbrev GridValues := ℕ → ℕ → ℝ

def Heat (a : ℕ) (X : GridValues) (i j : ℕ) : Prop :=
  (a : ℝ) * X (i+1) j = X i j + X i (j+1)

def InTriangle (f : ℕ → ℕ → Prop) (i j n : ℕ) : Prop :=
  ∀ u v : ℕ, u+v ≤ n → f (i+u) (j+v)

variable {a i j n r : ℕ} {X : GridValues}

theorem InTriangle.shift {f : ℕ → ℕ → Prop} (h : InTriangle f i j n)
    (s t m : ℕ) (hle : s+t+m ≤ n) : InTriangle f (i+s) (j+t) m := by
  intro u v huv
  rw [Nat.add_assoc, Nat.add_assoc]
  exact h _ _ (by omega)

theorem InTriangle.base {f : ℕ → ℕ → Prop} (h : InTriangle f i j n) : f i j := by
  simpa using h 0 0 (by omega)

theorem heat_zero_transfer (ha : 0 < a)
    (h : ∀ i j, i+j+1 < r → Heat a X i j)
    (h₀ : ∀ j < r, X 0 j = 0) : ∀ i j, i+j < r → X i j = 0 := by
  intro i
  induction i with
  | zero =>
    intro j hj
    exact h₀ _ (by omega)
  | succ i ih =>
    intro j hj
    have he := h i j (by omega)
    unfold Heat at he
    rw [ih j (by omega), ih (j+1) (by omega), add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)

/-- Fixing a family of translates in the last coordinate gives
a row by row change of basis between the two axes. -/
theorem heat_matrix_transfer (ha : 0 < a) (F : ℕ → ℕ → Fin r → ℝ)
    (h : ∀ i j, i+j+1 < r → ∀ d, Heat a (fun u v => F u v d) i j)
    (hx : (Matrix.of fun (i d : Fin r) => F i.val 0 d).det ≠ 0) :
    (Matrix.of fun (j d : Fin r) => F 0 j.val d).det ≠ 0 := by
  intro hy
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hy
  let Y := fun i j => ∑ d, F i j d * v d
  have hyh : ∀ i j, i+j+1 < r → Heat a Y i j := by
    intro i j hij
    unfold Heat Y
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := h i j hij d
    unfold Heat at hd
    simpa only [mul_assoc, add_mul] using congrArg (· * v d) hd
  have hy₀ : ∀ j < r, Y 0 j = 0 := fun j hj => congrFun he ⟨j,hj⟩
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero hx
  funext i
  exact heat_zero_transfer ha hyh hy₀ i.val 0 (by omega)

/-- The horizontal Hankel form is nonsingular if and only if the
vertical form is. Only the direction needed for the strips is used. -/
theorem vertical_head (ha : 0 < a)
    (h : ∀ i j, i+j+1 < r+r → Heat a X i j)
    (hx : (headBlock r (fun i => X i 0)).det ≠ 0) :
    (headBlock r (fun j => X 0 j)).det ≠ 0 := by
  have hh : ∀ i j, i+j+1 < r → ∀ d : Fin r,
      Heat a (fun u v => X (u+d.val) v) i j := by
    intro i j hij d
    dsimp only [Heat]
    rw [Nat.add_right_comm i 1 d.val]
    exact h _ _ (by omega)
  have hm := heat_matrix_transfer ha (fun i j d => X (i+d.val) j) hh hx
  simp only [Nat.zero_add] at hm
  apply heat_matrix_transfer ha (fun i j d => X i (j+d.val))
  · intro i j hij d
    dsimp only [Heat]
    rw [Nat.add_right_comm j 1 d.val]
    exact h _ _ (by omega)
  · rw [← Matrix.det_transpose]
    simpa only [Nat.zero_add] using hm

end
end TwoStrips
