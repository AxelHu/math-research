import PairedEntropy.Removal

/-! A longest residual vector controls one full reciprocal pair of widths. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {U : Submodule ℝ E} {S : Finset I} {T : Finset K} {x : I → E} {y : K → E}
  {M P B : ℝ}

/-- Coordinates x and y may be non-injective. We count the labels. -/
structure Pairing (U : Submodule ℝ E) (S : Finset I) (T : Finset K)
    (x : I → E) (y : K → E) (M P B : ℝ) : Prop where
  left : ∀ i ∈ S, x i ∈ U ∧ ‖x i‖ ≤ M
  right : ∀ j ∈ T, y j ∈ U ∧ ‖y j‖ ≤ M
  scalar : ∀ i ∈ S, ∀ j ∈ T, B * |⟪x i,y j⟫| ≤ P

/-- The maximal first-side length is σ. The second width τ is the
maximum of the scalar projections onto e, even if σ = 0. -/
structure Widths (U : Submodule ℝ E) (S : Finset I) (T : Finset K)
    (x : I → E) (y : K → E) (M P B : ℝ) (e : E) (σ τ : ℝ) : Prop where
  mem : e ∈ U
  unit : ‖e‖ = 1
  first : ∀ i ∈ S, |⟪e,x i⟫| ≤ σ
  second : ∀ j ∈ T, |⟪e,y j⟫| ≤ τ
  first_pos : 0 ≤ σ
  second_pos : 0 ≤ τ
  first_le : σ ≤ M
  second_le : τ ≤ M
  pair : B * σ * τ ≤ P

theorem unit_bound {e : E} (he : ‖e‖ = 1) (v : E) : |⟪e,v⟫| ≤ ‖v‖ := by
  simpa only [he,one_mul] using abs_real_inner_le_norm e v

theorem normalize_vec {e : E} (he : e ≠ 0) : ‖(‖e‖:ℝ)⁻¹ • e‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

theorem pivot [FiniteDimensional ℝ E] {n : ℕ} (hd : finrank ℝ U = n+1)
    (hs : S.Nonempty) (ht : T.Nonempty) (hP : 0 ≤ P)
    (D : Pairing U S T x y M P B) : ∃ e σ τ, Widths U S T x y M P B e σ τ := by
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun i => ‖x i‖) hs
  have axis : ∃ e : E, e ∈ U ∧ ‖e‖ = 1 ∧
      ∀ j ∈ T, B * ‖x i‖ * |⟪e,y j⟫| ≤ P := by
    by_cases hz : x i = 0
    · have hu : U ≠ ⊥ := fun h => by
        have := Submodule.finrank_eq_zero.mpr h
        omega
      obtain ⟨v,hv,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
      exact ⟨_,U.smul_mem (‖v‖:ℝ)⁻¹ hv,normalize_vec h₀,fun _ _ => by simpa [hz]⟩
    · refine ⟨_,U.smul_mem (‖x i‖:ℝ)⁻¹ (D.left i hi).1,normalize_vec hz,?_⟩
      intro j hj
      have he : 0 < ‖x i‖ := norm_pos_iff.mpr hz
      rw [real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr he.le),
        mul_assoc,← mul_assoc ‖x i‖,mul_inv_cancel₀ he.ne',one_mul]
      exact D.scalar i hi j hj
  obtain ⟨e,he,h₁,hpair⟩ := axis
  obtain ⟨j,hj,hn⟩ := exists_max_image T (fun j => |⟪e,y j⟫|) ht
  exact ⟨e,‖x i‖,|⟪e,y j⟫|,he,h₁,fun k hk => (unit_bound h₁ _).trans (hm k hk),
    hn,norm_nonneg _,abs_nonneg _,(D.left i hi).2,(unit_bound h₁ _).trans (D.right j hj).2,
    hpair j hj⟩

end PairedEntropy
