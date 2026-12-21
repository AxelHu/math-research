import ExposureLength.PriceDelete
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A common nonzero value turns affine independence into
linear independence. The annihilator then pays for every
retained support row. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

open Module

variable {κ : Type*} [Fintype κ] {G : κ → E →ₗ[ℝ] ℝ}

theorem rows_independent (ha : AffineIndependent ℝ G) {c : ℝ} (hc : 0 < c)
    (he : ∀ k, G k x = c) : LinearIndependent ℝ G := by
  rw [Fintype.linearIndependent_iff]
  intro a hs k
  have h0 : (∑ j, a j) * c = 0 := by
    have he' := DFunLike.congr_fun hs x
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,
      ← Finset.sum_mul,LinearMap.zero_apply] using he'
  have hx := (mul_eq_zero.mp h0).resolve_right hc.ne'
  exact ha.eq_zero_of_sum_eq_zero hx hs k (Finset.mem_univ k)

theorem rank_joint [FiniteDimensional ℝ E] (hi : LinearIndependent ℝ G)
    (hs : ∀ k, ∃ i ∈ S, F i = G k) (hcard : S.card ≤ Fintype.card κ) :
    S.card + finrank ℝ (jointKernel F S) ≤ finrank ℝ E := by
  let D := jointKernel F S
  have hsub : Submodule.span ℝ (Set.range G) ≤ D.dualAnnihilator := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    obtain ⟨i,hi',he⟩ := hs k
    rw [← he]
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hx => joint_iff.mp hx i hi'
  have hb := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hi] at hb
  rw [add_comm]
  exact (Nat.add_le_add_left (hcard.trans hb) _).trans
    (Subspace.finrank_add_finrank_dualAnnihilator_eq D).le

end TangentChains.Deletion
