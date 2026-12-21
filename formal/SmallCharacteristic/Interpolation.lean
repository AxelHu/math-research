import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Field

/-!
The generic-fiber interpolation in Lemma 6.2. A projectively distinct
spanning configuration in dimension r admits degree d-r+1 separators.
-/

open Module Submodule

namespace SmallCharacteristic.Interpolation

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
variable {P : ι → V}

/-- A product of linear forms separating one prescribed projective point. -/
theorem separator (hspan : span K (Set.range P) = ⊤)
    (hnz : ∀ i, P i ≠ 0)
    (hdist : ∀ i j, i ≠ j → P i ∉ K ∙ P j)
    (i : ι) :
    ∃ L : Fin (Fintype.card ι - finrank K V + 1) → (V →ₗ[K] K),
      (∏ a, L a (P i)) ≠ 0 ∧
      ∀ j, j ≠ i → (∏ a, L a (P j)) = 0 := by
  classical
  have hsingle : LinearIndepOn K P {i} := (linearIndepOn_singleton_iff K).2 (hnz i)
  let S := hsingle.extend (Set.subset_univ _)
  have hi : i ∈ S := hsingle.subset_extend (Set.subset_univ _) (Set.mem_singleton i)
  have hfull : ⊤ ≤ span K (Set.range (S.restrict P)) := by
    rw [Set.range_restrict, hsingle.span_image_extend_eq_span_image,
      Set.image_univ, hspan]
  let B : Basis S K V :=
    Basis.mk (hsingle.linearIndepOn_extend _).linearIndependent_restrict hfull
  let i₀ : S := ⟨i, hi⟩
  have outside : ∀ j : ↥(Sᶜ), ∃ f : V →ₗ[K] K, f (P i) ≠ 0 ∧ f (P j) = 0 := by
    intro j
    have hne : i ≠ j.val := fun eq => j.property (eq ▸ hi)
    obtain ⟨f, hf, hker⟩ := exists_le_ker_of_notMem (hdist i j hne)
    exact ⟨f, hf, hker (mem_span_singleton_self _)⟩
  choose extra hgood hzero using outside
  let L : Option ↥(Sᶜ) → (V →ₗ[K] K) := fun
    | none => B.coord i₀
    | some j => extra j
  have hcard : Fintype.card (Option ↥(Sᶜ)) = Fintype.card ι - finrank K V + 1 := by
    rw [Fintype.card_option, Fintype.card_compl_set, finrank_eq_card_basis B]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨L ∘ e.symm, ?_, ?_⟩
  · change (∏ a, (fun b => L b (P i)) (e.symm a)) ≠ 0
    rw [e.symm.prod_comp (fun b => L b (P i)), Fintype.prod_option]
    have h0 : B i₀ = P i := Basis.mk_apply ..
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr (fun j _ => hgood j))
    change B.coord i₀ (P i) ≠ 0
    rw [← h0, Basis.coord_apply, B.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  · intro j hne
    change (∏ a, (fun b => L b (P j)) (e.symm a)) = 0
    rw [e.symm.prod_comp (fun b => L b (P j)), Fintype.prod_option]
    by_cases hj : j ∈ S
    · have hj0 : B ⟨j, hj⟩ = P j := Basis.mk_apply ..
      have hsub : (⟨j, hj⟩ : S) ≠ i₀ := fun eq => hne (congrArg Subtype.val eq)
      apply mul_eq_zero_of_left
      change B.coord i₀ (P j) = 0
      rw [← hj0, Basis.coord_apply, B.repr_self, Finsupp.single_apply, if_neg hsub]
    · apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (i := (⟨j, hj⟩ : ↥(Sᶜ))) (Finset.mem_univ _) (hzero _)

/-- Coordinate monomials of a fixed degree test products of arbitrary forms. -/
theorem trace_linear_forms {τ : Type*} [Fintype τ] (B : Basis τ K V) (w : ι → K)
    {n : ℕ} (moments : ∀ j : Fin n → τ,
      ∑ i, w i * ∏ a, B.coord (j a) (P i) = 0)
    (L : Fin n → (V →ₗ[K] K)) : ∑ i, w i * ∏ a, L a (P i) = 0 := by
  classical
  have expand (v : V) (a : Fin n) :
      L a v = ∑ j, B.coord j v * L a (B j) := by
    simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using
      congrArg (L a) (B.sum_repr v).symm
  have expandProduct (v : V) :
      (∏ a, L a v) = ∑ j : Fin n → τ, (∏ a, B.coord (j a) v) * ∏ a, L a (B (j a)) := by
    have h := Fintype.prod_sum (fun (a : Fin n) (b : τ) => B.coord b v * L a (B b))
    simp_rw [← expand, Finset.prod_mul_distrib] at h
    exact h
  simp_rw [expandProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [← mul_assoc, ← Finset.sum_mul, moments, zero_mul]

/-- The generic-fiber trace pairing is already nondegenerate on the
coordinate monomials used in the proof. -/
theorem trace_vanish {τ : Type*} [Fintype τ] (B : Basis τ K V) (w : ι → K)
    (hspan : span K (Set.range P) = ⊤) (hnz : ∀ i, P i ≠ 0)
    (hdist : ∀ i j, i ≠ j → P i ∉ K ∙ P j)
    (moments : ∀ j : Fin (Fintype.card ι - finrank K V + 1) → τ,
      ∑ i, w i * ∏ a, B.coord (j a) (P i) = 0) : w = 0 := by
  funext i
  obtain ⟨L, hL, hz⟩ := separator hspan hnz hdist i
  have ht := trace_linear_forms B w moments L
  rw [Finset.sum_eq_single i] at ht
  · exact (mul_eq_zero.mp ht).resolve_right hL
  · intro j _ hji
    rw [hz j hji, mul_zero]
  · simp

end SmallCharacteristic.Interpolation
