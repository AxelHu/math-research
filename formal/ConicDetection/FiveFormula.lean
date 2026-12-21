import ConicDetection.FiveChart

/-!
# Two independent scalars for the five-site construction

Hold the three translation lines fixed. The first two reflection lines
have prescribed roots and separate scales. Their negative sum is the
third line. A common translation supplies the remaining parameters.
-/

namespace ConicDetection.Three.Five

open PhaseDetection.Refinement

variable {F J : Type*} [Field F]

theorem basis_at (x y : Option F) : atPoint (basis x) y = bracket y x := by
  simp [basis, atPoint, bracket]
  ring

theorem basis_det (x y : Option F) : det (basis x) (basis y) = -bracket x y := by
  simp [basis, det, bracket]
  ring

variable (e : Labeling J) (p : J → Option F)

noncomputable def L (i : Fin 3) := lines (left e p) i

noncomputable def r (i : Fin 3) := basis (right e p i)

noncomputable def R (z : F × F) : Fin 3 → Line F :=
  ![z.1 • r e p 0, z.2 • r e p 1, -(z.1 • r e p 0) - z.2 • r e p 1]

theorem R_sum (z : F × F) : R e p z 2 = -R e p z 0 - R e p z 1 := rfl

private theorem R_add (x y : F × F) (i : Fin 3) :
    R e p (x+y) i = R e p x i + R e p y i := by
  fin_cases i <;> simp [R, add_smul]
  abel

private theorem R_smul (a : F) (x : F × F) (i : Fin 3) :
    R e p (a • x) i = a • R e p x i := by
  fin_cases i <;> simp [R, mul_smul, smul_sub]

private theorem product_add (u v w : Line F) :
    product u (v+w) = product u v + product u w := by
  ext <;> simp [product] <;> ring

private theorem product_smul (u v : Line F) (c : F) :
    product u (c • v) = c • product u v := by
  ext <;> simp [product] <;> ring

/-- One copy of the ambient row space and a plane of residual coordinates. -/
noncomputable def rows : Quad F × F × F →ₗ[F] Tables (Fin 3) (Quad F) where
  toFun z :=
    (translate z.1 (input (L e p) (R e p z.2) ∘ (twist e).symm),
     translate z.1 (output (L e p) (R e p z.2)))
  map_add' x y := by
    apply Prod.ext <;> funext i <;>
      simp only [translate, input, output, Function.comp_apply, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, R_add, product_add] <;> abel
  map_smul' a z := by
    apply Prod.ext <;> funext i <;>
      simp only [translate, input, output, Function.comp_apply, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, R_smul, product_smul, RingHom.id_apply, smul_add, smul_sub]

theorem row_diff (z : Quad F × F × F) (i j : Fin 3) :
    (rows e p z).1 (twist e i) - (rows e p z).2 j =
      product (L e p (i-j)) (R e p z.2 (i+j)) := by
  change z.1 + input _ _ ((twist e).symm (twist e i)) - (z.1 + output _ _ j) = _
  rw [Equiv.symm_apply_apply, add_sub_add_left_eq_sub]
  exact factor (lines_sum _) (R_sum e p z.2) i j

theorem anchor (z : Quad F × F × F) : (rows e p z).2 0 = z.1 := by
  change z.1 + output (L e p) (R e p z.2) 0 = _
  simp [output]

theorem at_zero (z : Quad F × F × F) :
    (rows e p z).1 (twist e 0) - (rows e p z).2 0 =
      z.2.1 • product (L e p 0) (r e p 0) := by
  rw [row_diff, sub_zero, add_zero]
  exact product_smul _ _ _

theorem at_one (z : Quad F × F × F) :
    (rows e p z).1 (twist e 1) - (rows e p z).2 0 =
      z.2.2 • product (L e p 1) (r e p 1) := by
  rw [row_diff, sub_zero, add_zero]
  exact product_smul _ _ _

theorem R_at (z : F × F) (k : Fin 3) (hk : k ≠ 2) :
    atPoint (R e p z k) (right e p k) = 0 := by
  have h (c : F) (x : Option F) : atPoint (c • basis x) x = 0 := by
    simp [atPoint,basis]
    ring
  fin_cases k
  · exact h z.1 _
  · exact h z.2 _
  · exact (hk rfl).elim

theorem diagonal (z : Quad F × F × F) :
    Match (read p) (firstPerm e) (firstPerm e) (rows e p z).1 (rows e p z).2 := by
  intro t j
  obtain ⟨a,ha,rfl⟩ := covered e t
  rw [and_self, arranged e ha, label, Equiv.Perm.mul_apply, eq_comm, ← sub_eq_zero,
      ← map_sub, row_diff]
  change eval _ _ = _
  rw [eval_product]
  cases a with
  | inl i =>
    change atPoint (L e p (j+i-j)) (left e p i) * _ = 0
    rw [add_sub_cancel_left]
    exact mul_eq_zero_of_left (lines_at _ i) _
  | inr k =>
    change _ * atPoint (R e p z.2 (k-j+j)) (right e p k) = 0
    rw [sub_add_cancel]
    exact mul_eq_zero_of_right _ (R_at e p z.2 k (fun h => ha (congrArg Sum.inr h)))

/-- The nonzero coefficient of the split quadratic form. -/
noncomputable def scale : F :=
  2 * det (L e p 0) (L e p 1) * det (r e p 0) (r e p 1)

theorem scale_ne (hF : ringChar F ≠ 2) (hp : Function.Injective p) : scale e p ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (Ring.two_ne_zero hF) (det_lines (left_injective e hp))) ?_
  simp [r, basis_det, right_distinct e hp]

theorem formula [Fintype J] (hn : Fintype.card J = 5) (hp : Function.Injective p)
    (z : Quad F × F × F) :
    defect (phase F) (rows e p z).1 (rows e p z).2 = scale e p * z.2.1 * z.2.2 := by
  classical
  let X := input (L e p) (R e p z.2)
  let Y := output (L e p) (R e p z.2)
  have hm : Match (read p) (firstPerm e) (firstPerm e) (X ∘ (twist e).symm) Y := by
    have h := diagonal e p (0,z.2)
    change Match _ _ _ (translate 0 (X ∘ (twist e).symm)) (translate 0 Y) at h
    have ht (U : Fin 3 → Quad F) : translate 0 U = U := by funext i; exact zero_add _
    rwa [ht, ht] at h
  change defect _ (translate z.1 (X ∘ (twist e).symm)) (translate z.1 Y) = _
  rw [hm.defect_translate ((conic_agreement hp).separates (by omega))]
  have hu : defect (phase F) (X ∘ (twist e).symm) Y = defect (phase F) X Y := by
    exact congrArg (· - ∑ i, phase F (Y i)) (Equiv.sum_comp (twist e).symm
      (fun i => phase F (X i)))
  rw [hu]
  unfold X Y
  rw [defect_value (L := L e p) (lines_sum _) (R_sum e p z.2)]
  simp [scale, R, det]
  ring

end ConicDetection.Three.Five
