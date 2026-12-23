import CutOverlaps.PlaceSelectBound

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

/-- Inequalities with arbitrary fixed outer factors are inherited
under concatenation. This lets us insert inverses one at a time. -/
def Stable (v : Place) (D : Finset Mat) (X : Mat) : Prop :=
  ∀ L R : Mat, ∀ C : ℝ, (∀ W ∈ words D, mag v (L*W*R) ≤ C) → mag v (L*X*R) ≤ C

variable {D : Finset Mat} {v : Place} {X Y : Mat}

theorem Stable.word (h : X ∈ words D) : Stable v D X :=
  fun _ _ _ p => p X h

theorem Stable.mul (x : Stable v D X) (y : Stable v D Y) : Stable v D (X*Y) := by
  intro L R C h
  suffices mag v (L*X*(Y*R)) ≤ C by simpa only [mul_assoc] using this
  apply x
  intro W hw
  rw [← mul_assoc]
  apply y
  intro U hu
  simpa only [mul_assoc] using h (W*U) (mul_mem hw hu)

theorem eval_power (good : Limited v D) (h : X ∈ words D)
    {a b : ℂ} (sum : a + b = X.trace) (prod : a * b = X.det) (ne : a ≠ b) : v a ≤ 1 := by
  by_contra! hi
  obtain ⟨P,p,e⟩ := large_basis sum prod ne
  obtain ⟨C,hC⟩ := good
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(2*mag v P⁻¹*C)*mag v P) hi
  have t := mag_prod (mag_prod (le_refl (mag v P⁻¹)) (hC _ (pow_mem h n))) (le_refl (mag v P))
  have z := mag_le.mp t 0 0
  rw [diag_exponents p e] at z
  change v (a^n) ≤ _ at z
  rw [map_pow] at z
  exact hn.not_ge z

theorem eval_trace (good : Limited v D) (h : X ∈ words D) (u : Signed X)
    (na : IsNonarchimedean v) : v X.trace ≤ 1 := by
  obtain ⟨a,b,e,k⟩ := roots X
  rw [← e]
  apply (na a b).trans
  by_cases ab : a = b
  · subst b
    have hv := u.abs v
    rw [← k,map_mul] at hv
    rw [max_self]
    nlinarith [sq_nonneg (v a - 1)]
  exact max_le (eval_power good h e k ab)
    (eval_power good h ((add_comm _ _).trans e) ((mul_comm _ _).trans k) (Ne.symm ab))

theorem inverse_linear (X : Mat) : X⁻¹ = X.det⁻¹ • (X.trace • (1:Mat) - X) := by
  rw [inv_def,Ring.inverse_eq_inv]
  congr 1
  rw [adjugate_fin_two,trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem stable_na (good : Limited v D) (h : X ∈ words D) (u : Signed X)
    (na : IsNonarchimedean v) : Stable v D X⁻¹ := by
  intro L R C bound
  apply mag_le.mpr
  intro i j
  rw [inverse_linear,mul_smul_comm,smul_mul_assoc,mul_sub,mul_smul_comm,sub_mul,
    smul_mul_assoc,smul_apply,sub_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    map_mul,map_inv₀,u.abs v,inv_one,one_mul,sub_eq_add_neg]
  apply (na _ _).trans
  rw [v.map_neg,map_mul]
  refine max_le ?_ (mag_le.mp (bound X h) i j)
  exact (mul_le_of_le_one_left (v.nonneg _) (eval_trace good h u na)).trans
    (mag_le.mp (bound 1 (one_mem _)) i j)

end CutOverlaps.PlaceSelect
