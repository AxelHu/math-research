import PhaseDetection.MDSTrade

/-!
# Exact matching space of a complementary-partition test

The free variables are the common translation w and two scalars s,t.
The entire defect is the product st times the polar difference. In
particular this description concerns the original three-row test,
without any further permutation refinement.
-/

namespace PhaseDetection.MDS.Frame

open Refinement

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

def decode (L : J → V →ₗ[F] F) (j : J) (X Y : Fin 3 → V) : V × F × F :=
  (Y 1 + Y 2 - X 0, L j (X 0 - Y 2), L j (X 0 - Y 1))

theorem decode_translated (P R : Frame L d j) (w : V) (s t : F) :
    decode L j (translate w (P.input R s t)) (translate w (R.input P s t)) = (w,s,t) := by
  apply Prod.ext
  · change (w + s • P.a) + (w + t • P.b) - (w + (s • P.a + t • P.b)) = w
    abel
  apply Prod.ext
  · change L j ((w + (s • P.a + t • P.b)) - (w + t • P.b)) = s
    rw [add_sub_add_left_eq_sub, add_sub_cancel_right, map_smul, P.ua, smul_eq_mul, mul_one]
  · change L j ((w + (s • P.a + t • P.b)) - (w + s • P.a)) = t
    rw [add_sub_add_left_eq_sub, add_sub_cancel_left, map_smul, P.ub, smul_eq_mul, mul_one]

variable [Fintype J]

/-- Recover the two parameters from any legal match. The permutation at
the anchor ensures that the same parameters apply to the opposite pair. -/
theorem differences (P R : Frame L d j) (h : Full L d)
    {X Y : Fin 3 → V} (hm : Match L (P.perm R) (P.perm R) X Y) :
    X 0 - Y 2 = L j (X 0 - Y 2) • P.a ∧
    X 0 - Y 1 = L j (X 0 - Y 1) • P.b ∧
    Y 0 - X 2 = L j (X 0 - Y 2) • R.a ∧
    Y 0 - X 1 = L j (X 0 - Y 1) • R.b := by
  have anchor (k : Fin 3) : L j (Y k) = L j (X k) := by
    rw [(hm j k).1, P.perm_anchor]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply P.line_a h
    intro i hi
    rw [map_sub, (hm i 2).1, P.perm_a R hi, sub_self]
  · apply P.line_b h
    intro i hn hi
    rw [map_sub, (hm i 1).1, P.perm_b R hn hi, sub_self]
  · have eq : L j (X 0 - Y 2) = L j (Y 0 - X 2) := by
      rw [map_sub, map_sub, anchor, anchor]
    rw [eq]
    apply R.line_a h
    intro i hi
    rw [map_sub, (hm i 0).1, P.perm_c R hi, sub_self]
  · have eq : L j (X 0 - Y 1) = L j (Y 0 - X 1) := by
      rw [map_sub, map_sub, anchor, anchor]
    rw [eq]
    apply R.line_b h
    intro i hn hi
    rw [map_sub, (hm i 0).1, P.perm_e R hn hi, sub_self]

theorem reconstruct (P R : Frame L d j) (h : Full L d)
    {X Y : Fin 3 → V} (hm : Match L (P.perm R) (P.perm R) X Y) :
    let z := decode L j X Y
    translate z.1 (P.input R z.2.1 z.2.2) = X ∧
      translate z.1 (R.input P z.2.1 z.2.2) = Y := by
  obtain ⟨ha, hb, hc, he⟩ := P.differences R h hm
  have sum := hm.sum_eq h.inj
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at sum
  have eq : Y 0 = X 0 + X 1 + X 2 - (Y 1 + Y 2) := by rw [sum]; abel
  have row : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  constructor
  · funext k
    rcases row k with rfl | rfl | rfl <;>
      simp only [decode, translate, input, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← ha, ← hb, ← hc, ← he, eq] <;> abel
  · funext k
    rcases row k with rfl | rfl | rfl <;>
      simp only [decode, translate, input, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← ha, ← hb, ← hc, ← he, eq] <;> abel

/-- No other summands occur in the permutation moment. -/
noncomputable def parametrization (P R : Frame L d j) (h : Full L d) :
    (V × F × F) ≃ {z : Tables (Fin 3) V // Match L (P.perm R) (P.perm R) z.1 z.2} where
  toFun z := ⟨(translate z.1 (P.input R z.2.1 z.2.2), translate z.1 (R.input P z.2.1 z.2.2)),
    (P.matched R z.2.1 z.2.2).translate_rows z.1⟩
  invFun z := decode L j z.val.1 z.val.2
  left_inv z := P.decode_translated R z.1 z.2.1 z.2.2
  right_inv z := by
    obtain ⟨he, hf⟩ := P.reconstruct R h z.property
    exact Subtype.ext (Prod.ext he hf)

theorem parametrization_defect (P R : Frame L d j) (h : Full L d)
    (Q : QuadraticForm F V) (z : V × F × F) :
    defect Q (P.parametrization R h z).val.1 (P.parametrization R h z).val.2 =
      P.delta R Q * (z.2.1 * z.2.2) :=
  ((P.matched R _ _).defect_translate h.inj Q z.1).trans (P.response R Q _ _)

end PhaseDetection.MDS.Frame
