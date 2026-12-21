import ConicDetection.FiveFormula

/-!
# Three distinguished directions in the parameter plane

To impose the missing reflection at a translation site, require the
third reflection line to vanish there. This cuts out one nonsingular
direction for the split quadratic form at each of the three sites.
-/

namespace ConicDetection.Three.Five

open PhaseDetection.Refinement

variable {F J : Type*} [Field F] (e : Labeling J)

/-- Substitute the missing permutation at translation i. -/
def Switched (τ : J → S3) (i : Fin 3) : Prop :=
  τ (slot e (.inl i)) = e none ∧
    ∀ j, j ≠ slot e (.inl i) → τ j = firstPerm e j

theorem pattern_iff (τ : J → S3) :
    FivePattern (firstPerm e) τ ↔ τ = firstPerm e ∨ ∃ i, Switched e τ i := by
  constructor
  · rintro ⟨_,h | ⟨t,hm,hs,hr⟩⟩
    · exact .inl h
    have he := firstPerm_missing e hm
    rw [← he] at hs
    obtain ⟨i,rfl⟩ := opposite_slot e t hs
    exact .inr ⟨i,he.symm,hr⟩
  · rintro (h | ⟨i,he,hr⟩)
    · exact ⟨firstPerm_injective e,.inl h⟩
    refine ⟨firstPerm_injective e,.inr ⟨slot e (.inl i), ?_, ?_, hr⟩⟩
    · rw [he]
      exact firstPerm_ne e
    · rw [he]
      exact left_opposite e i

variable (p : J → Option F)

/-- First and second coordinates of the direction cut out by site i. -/
noncomputable def A (i : Fin 3) := bracket (left e p i) (right e p 1)

noncomputable def B (i : Fin 3) := -bracket (left e p i) (right e p 0)

theorem A_ne (hp : Function.Injective p) (i : Fin 3) : A e p i ≠ 0 := by
  simp [A, across e hp i 1 (by decide)]

theorem B_ne (hp : Function.Injective p) (i : Fin 3) : B e p i ≠ 0 := by
  simp [B, across e hp i 0 (by decide)]

theorem distinct_directions (hp : Function.Injective p) {i j : Fin 3} (h : i ≠ j) :
    A e p i * B e p j - A e p j * B e p i ≠ 0 := by
  have hu : A e p i * B e p j - A e p j * B e p i =
      bracket (left e p i) (left e p j) * bracket (right e p 0) (right e p 1) := by
    simp only [A, B, bracket]
    ring
  rw [hu]
  simp [(left_injective e hp).ne h, right_distinct e hp]

private theorem both_zero {x : Option F} {u v : Line F}
    (hu : atPoint u x = 0) (hv : atPoint v x = 0) : det u v = 0 := by
  cases x with
  | none =>
    simp [atPoint, first, second] at hu hv
    simp [det, hu, hv]
  | some x =>
    simp [atPoint, first, second] at hu hv
    unfold det
    linear_combination v.2 * hu - u.2 * hv

/-- Requiring the missing permutation at any point is precisely a
vanishing condition for the free reflection line. -/
theorem missing_iff (hp : Function.Injective p) (z : Quad F × F × F) (x : Option F) :
    (∀ j, eval x ((rows e p z).2 j) = eval x ((rows e p z).1 (e none j))) ↔
      atPoint (R e p z.2 2) x = 0 := by
  have eq (j : Fin 3) :
      eval x ((rows e p z).1 (e none j)) - eval x ((rows e p z).2 j) =
        atPoint (L e p (2-j-j)) x * atPoint (R e p z.2 2) x := by
    rw [← map_sub, ← label_missing e, label, Equiv.Perm.mul_apply, row_diff, eval_product]
    change atPoint (L e p (2-j-j)) x * atPoint (R e p z.2 (2-j+j)) x = _
    rw [sub_add_cancel]
  constructor
  · intro h
    by_contra hn
    have hz (j : Fin 3) : atPoint (L e p (2-j-j)) x = 0 :=
      (mul_eq_zero.mp ((eq j).symm.trans (sub_eq_zero.mpr (h j).symm))).resolve_right hn
    have h0 := hz 1
    have h1 := hz 2
    rw [show (2-1-1 : Fin 3) = 0 by decide] at h0
    rw [show (2-2-2 : Fin 3) = 1 by decide] at h1
    exact det_lines (left_injective e hp) (both_zero h0 h1)
  · intro h j
    exact (sub_eq_zero.mp ((eq j).trans (mul_eq_zero_of_right _ h))).symm

/-- The extra matching constraint has a single explicit linear equation. -/
theorem switched_iff (hp : Function.Injective p) {τ : J → S3} {i : Fin 3}
    (ht : Switched e τ i) (z : Quad F × F × F) :
    Match (read p) (firstPerm e) τ (rows e p z).1 (rows e p z).2 ↔
      z.2.1 * B e p i = z.2.2 * A e p i := by
  have hv : atPoint (R e p z.2 2) (left e p i) = z.2.1 * B e p i - z.2.2 * A e p i := by
    simp [atPoint, R, r, basis, A, B, bracket]
    ring
  rw [← sub_eq_zero, ← hv, ← missing_iff e p hp]
  constructor
  · intro h j
    have hj := (h (slot e (.inl i)) j).2
    rw [ht.1] at hj
    exact hj
  · intro h t j
    have hj := (diagonal e p z t j).1
    refine ⟨hj,?_⟩
    by_cases he : t = slot e (.inl i)
    · rw [he,ht.1]
      exact h j
    · rw [ht.2 t he]
      exact hj

end ConicDetection.Three.Five
