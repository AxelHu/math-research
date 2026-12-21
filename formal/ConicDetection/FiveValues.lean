import ConicDetection.FivePlane
import ConicDetection.FiveSwitch

/-!
# The two normal forms at five sites

Equal permutations leave a split quadratic plane modulo translations.
Changing one site in an effective wiring leaves one line on which the
quadratic form does not vanish identically.
-/

namespace ConicDetection.Three

open PhaseDetection.Refinement

variable {F J : Type*} [Field F] {p : J → Option F} {π τ : J → S3}

namespace Five

variable (e : Labeling J) (p : J → Option F)

/-- Parameterize the extra equation by (u,v) = t(A,B). -/
noncomputable def ray (i : Fin 3) : Quad F × F →ₗ[F] Quad F × F × F where
  toFun wt := (wt.1, wt.2 * A e p i, wt.2 * B e p i)
  map_add' x y := by simp [add_mul]
  map_smul' a x := by simp [mul_assoc]

theorem ray_injective (hp : Function.Injective p) (i : Fin 3) :
    Function.Injective (ray e p i) := by
  intro x y h
  obtain ⟨hw,hu⟩ := Prod.mk.inj
    (show (x.1, x.2 * A e p i, x.2 * B e p i) = (y.1, y.2 * A e p i, y.2 * B e p i) from h)
  exact Prod.ext hw (mul_right_cancel₀ (A_ne e p hp i) (congrArg Prod.fst hu))

theorem ray_image (hp : Function.Injective p) (i : Fin 3) (z : Quad F × F × F) :
    (∃ wt, ray e p i wt = z) ↔ z.2.1 * B e p i = z.2.2 * A e p i := by
  constructor
  · rintro ⟨wt,rfl⟩
    change wt.2 * A e p i * B e p i = wt.2 * B e p i * A e p i
    ring
  · intro hz
    refine ⟨(z.1, z.2.1 / A e p i),?_⟩
    change (z.1, z.2.1 / A e p i * A e p i, z.2.1 / A e p i * B e p i) = z
    rw [div_mul_cancel₀ _ (A_ne e p hp i), div_mul_eq_mul_div, hz,
      mul_div_cancel_right₀ _ (A_ne e p hp i)]

theorem ray_match (hp : Function.Injective p) {i : Fin 3} (ht : Switched e τ i)
    (wt : Quad F × F) :
    rows e p (ray e p i wt) ∈ matchingSpace (read p) (firstPerm e) τ :=
  (switched_iff e p hp ht _).mpr ((ray_image e p hp i _).mp ⟨wt,rfl⟩)

theorem translation (w : Quad F) (i : Fin 3) :
    (rows e p (w,0,0)).1 i = w ∧ (rows e p (w,0,0)).2 i = w := by
  have hz (j : Fin 3) : R e p (0,0) j = 0 := by fin_cases j <;> simp [R]
  change w + input (L e p) (R e p (0,0)) ((twist e).symm i) = w ∧
    w + output (L e p) (R e p (0,0)) i = w
  simp [input, output, hz, product]

variable [Fintype J]

noncomputable def line (hF : ringChar F ≠ 2) (hn : Fintype.card J = 5)
    (hp : Function.Injective p) {i : Fin 3} (ht : Switched e τ i) :
    (Quad F × F) ≃ₗ[F] matchingSpace (read p) (firstPerm e) τ := by
  let f := ((rows e p).comp (ray e p i)).codRestrict
    (matchingSpace (read p) (firstPerm e) τ) (ray_match e p hp ht)
  apply LinearEquiv.ofBijective f
  constructor
  · exact fun _ _ h => ray_injective e p hp i
      (rows_injective e p hF hn hp (congrArg Subtype.val h))
  · rintro ⟨⟨X,Y⟩,h⟩
    change Match (read p) (firstPerm e) τ X Y at h
    have hd : Match (read p) (firstPerm e) (firstPerm e) X Y :=
      fun t j => ⟨(h t j).1,(h t j).1⟩
    obtain ⟨z,hz⟩ := rows_complete e p hF hn hp hd
    have hz' : Match (read p) (firstPerm e) τ (rows e p z).1 (rows e p z).2 := by
      rw [hz]
      exact h
    obtain ⟨wt,hwt⟩ := (ray_image e p hp i z).mpr ((switched_iff e p hp ht z).mp hz')
    exact ⟨wt,Subtype.ext ((congrArg (rows e p) hwt).trans hz)⟩

theorem line_formula (hF : ringChar F ≠ 2) (hn : Fintype.card J = 5)
    (hp : Function.Injective p) {i : Fin 3} (ht : Switched e τ i) (wt : Quad F × F) :
    defect (phase F) (line e p hF hn hp ht wt).val.1 (line e p hF hn hp ht wt).val.2 =
      scale e p * A e p i * B e p i * wt.2 ^ 2 := by
  change defect _ (rows e p (ray e p i wt)).1 (rows e p (ray e p i wt)).2 = _
  rw [formula e p hn hp]
  change scale e p * (wt.2 * A e p i) * (wt.2 * B e p i) = _
  ring

end Five

open Five

variable [Fintype J]

/-- The entire matching space for identical injective families, over any
field of characteristic different from two. -/
theorem five_sites_plane (hF : ringChar F ≠ 2) (hn : Fintype.card J = 5)
    (hp : Function.Injective p) (hπ : Function.Injective π) :
    ∃ (c : F) (E : (Quad F × F × F) ≃ₗ[F] matchingSpace (read p) π π), c ≠ 0 ∧
      (∀ z, defect (phase F) (E z).val.1 (E z).val.2 = c * z.2.1 * z.2.2) ∧
      ∀ w i, (E (w,0,0)).val.1 i = w ∧ (E (w,0,0)).val.2 i = w := by
  obtain ⟨e,rfl⟩ := exists_labeling hn hπ
  exact ⟨scale e p, plane e p hF hn hp, scale_ne e p hF hp,
    formula e p hn hp,translation e p⟩

/-- A permitted change at exactly one site cuts the plane down to a
line with a nonzero quadratic coefficient. -/
theorem five_sites_line (hF : ringChar F ≠ 2) (hn : Fintype.card J = 5)
    (hp : Function.Injective p) (h : FivePattern π τ) (hne : τ ≠ π) :
    ∃ (c : F) (E : (Quad F × F) ≃ₗ[F] matchingSpace (read p) π τ), c ≠ 0 ∧
      (∀ wt, defect (phase F) (E wt).val.1 (E wt).val.2 = c * wt.2 ^ 2) ∧
      ∀ w i, (E (w,0)).val.1 i = w ∧ (E (w,0)).val.2 i = w := by
  obtain ⟨e,rfl⟩ := exists_labeling hn h.1
  obtain ⟨i,ht⟩ := ((pattern_iff e τ).mp h).resolve_left hne
  refine ⟨scale e p * A e p i * B e p i, line e p hF hn hp ht,
    mul_ne_zero (mul_ne_zero (scale_ne e p hF hp) (A_ne e p hp i)) (B_ne e p hp i),
    line_formula e p hF hn hp ht, ?_⟩
  intro w j
  have hz : ray e p i (w,0) = (w,0,0) := by simp [ray]
  change (rows e p (ray e p i (w,0))).1 j = w ∧ (rows e p (ray e p i (w,0))).2 j = w
  rw [hz]
  exact translation e p w j

end ConicDetection.Three
