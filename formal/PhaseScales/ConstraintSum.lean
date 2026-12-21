import PhaseScales.SumStability
import PhaseScales.BorderedStability
import PhaseScales.ShortRatio

/-!
# Recovering constrained sums from bordered matrices

Character orthogonality performs the sum over the Lagrange multipliers.
The multiplier count is independent of the phase matrix, so the equality
of the augmented sums transfers to the original sums.
-/

namespace PhaseScales

open Matrix Module LinearMap Finset

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

theorem augmented_value (D : Matrix I I F) (M : Matrix J I F) (v : I ⊕ J → F) :
    v ⬝ᵥ augmented D M *ᵥ v =
      (v ∘ Sum.inl) ⬝ᵥ D *ᵥ (v ∘ Sum.inl) +
        2 * ((v ∘ Sum.inr) ⬝ᵥ M *ᵥ (v ∘ Sum.inl)) := by
  rw [augmented, dotProduct_block, fromBlocks_mulVec, zero_mulVec, add_zero]
  change (v ∘ Sum.inl) ⬝ᵥ (D *ᵥ (v ∘ Sum.inl) + M.transpose *ᵥ (v ∘ Sum.inr)) +
    (v ∘ Sum.inr) ⬝ᵥ M *ᵥ (v ∘ Sum.inl) = _
  rw [dotProduct_add, dotProduct_mulVec _ M.transpose, vecMul_transpose,
    dotProduct_comm (M *ᵥ _), two_mul, add_assoc]

variable [Fintype F] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
private theorem linear_zero (l : (J → F) →ₗ[F] F) (hl : l ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∑ y, ψ (l y) = 0 := by
  have hex : ∃ y, l y ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp (hψ hy)
  change ∑ y, ψ.compAddMonoidHom l.toAddMonoidHom y = 0
  apply AddChar.sum_eq_zero_of_ne_one
  apply AddChar.ne_one_iff.mpr
  refine ⟨a • y, ?_⟩
  change ψ (l (a • y)) ≠ 1
  rw [map_smul, smul_eq_mul, mul_comm]
  exact ha

variable [DecidableEq F]

noncomputable def kernelSum (ψ : AddChar F ℂ) (D : Matrix I I F) (M : Matrix J I F) : ℂ :=
  ∑ x : {x : I → F // M *ᵥ x = 0}, ψ (x.val ⬝ᵥ D *ᵥ x.val)

/-- Exact factor for redundant multiplier rows. -/
theorem matSum_augmented (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (D : Matrix I I F) (M : Matrix J I F) :
    matSum ψ (augmented D M) = (Fintype.card F : ℂ) ^ Fintype.card J * kernelSum ψ D M := by
  let S (x : I → F) (y : J → F) := ψ (x ⬝ᵥ D *ᵥ x + 2 * (y ⬝ᵥ M *ᵥ x))
  have h : matSum ψ (augmented D M) = ∑ x, ∑ y, S x y := by
    rw [← Fintype.sum_prod_type' S]
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J F) _ _ fun v => ?_
    rw [augmented_value]
    rfl
  rw [h, ← Fintype.sum_subtype_add_sum_subtype (fun x => M *ᵥ x = 0)]
  have hz (x : {x : I → F // ¬ M *ᵥ x = 0}) : ∑ y, S x.val y = 0 := by
    let l := (2 : F) • dotDual F J (M *ᵥ x.val)
    have hl : l ≠ 0 := smul_ne_zero (Ring.two_ne_zero hF)
      ((map_ne_zero_iff _ (dotDual F J).injective).mpr x.property)
    have hh : ∑ y : J → F, ψ (2 * (y ⬝ᵥ M *ᵥ x.val)) = 0 := by
      simpa only [l, LinearMap.smul_apply, smul_eq_mul, dotDual_apply] using linear_zero l hl hψ
    simp only [S, AddChar.map_add_eq_mul, ← mul_sum, hh, mul_zero]
  simp_rw [hz]
  rw [sum_const_zero, add_zero, kernelSum, mul_sum]
  apply sum_congr rfl
  intro x _
  simp [S, x.property]

variable {p C : ℕ} [Fact p.Prime] {t : ZMod p}

/-- A prime-size lower bound for a difference in absolute values. -/
theorem kernelSum_norm_eq (ht : t ^ 2 = 2) (hF : ringChar (ZMod p) ≠ 2)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (D : Matrix I I OrderTwo) (hs : D.IsSymm) (M : Matrix J I OrderTwo)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (augmented D M i j) ≤ C)
    (hp : (C ^ (2 * Fintype.card I)) ^ 2 < p) :
    ‖kernelSum ψ (spec ht D) (spec ht M)‖ =
      ‖kernelSum ψ (spec (neg_root ht) D) (spec (neg_root ht) M)‖ := by
  have hr := spec_rank_eq ht _ (augmented_symm hs M) hC h hp
    (spec_augmented_bound ht D M) (spec_augmented_bound (neg_root ht) D M)
  have he := matSum_norm_eq hF hψ (spec_symm ht (augmented_symm hs M))
    (spec_symm (neg_root ht) (augmented_symm hs M)) hr
  rw [spec_augmented, spec_augmented, matSum_augmented hF hψ, matSum_augmented hF hψ,
    norm_mul, norm_mul] at he
  have hn : (Fintype.card (ZMod p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero _ hn)) he

/-- A norm-box lower bound for a difference of complex values. -/
theorem kernelSum_eq (ht : t ^ 2 = 2) (hF : ringChar (ZMod p) ≠ 2)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (D : Matrix I I OrderTwo) (hs : D.IsSymm) (M : Matrix J I OrderTwo)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (augmented D M i j) ≤ C)
    (hb : NormBox p (C ^ (2 * Fintype.card I))) :
    kernelSum ψ (spec ht D) (spec ht M) =
      kernelSum ψ (spec (neg_root ht) D) (spec (neg_root ht) M) := by
  have he := matSum_spec_eq ht hF hψ _ (augmented_symm hs M) hC h (hb.sq_lt ht hF)
    (spec_augmented_bound ht D M) (spec_augmented_bound (neg_root ht) D M) hb
  rw [spec_augmented, spec_augmented, matSum_augmented hF hψ, matSum_augmented hF hψ] at he
  have hn : (Fintype.card (ZMod p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ (pow_ne_zero _ hn) he

end PhaseScales
