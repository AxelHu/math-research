import TangentChains.MarkedMove
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A local obstruction to separation by fewer than n forms.
The step and double step avoid any continuity assumption on the
attainable directions. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {E Y ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
    [Fintype ι] {P : Set E} {z : E} {h : E →ₗ[ℝ] ℝ} {n : ℕ}

theorem rank_obstruction (F : ι → E →ₗ[ℝ] ℝ) (L : Y →ₗ[ℝ] E)
    (hmove : ∀ v : Y, v ≠ 0 → ∃ t : ℝ, z + t • L v ∈ P ∧ z + (2*t) • L v ∈ P)
    (ha : ∀ p ∈ P, (∀ i, F i p ≤ 0) → h p = 0)
    (hf : ∀ i, F i z ≤ 0) (hz : h z ≠ 0) :
    Module.finrank ℝ Y ≤ Fintype.card ι := by
  let f : Y →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (F i).comp L
  have hi : Function.Injective f := by
    intro u v huv
    by_contra hne
    have he (i : ι) : F i (L (u-v)) = 0 := by
      rw [map_sub,map_sub]
      exact sub_eq_zero.mpr (congrFun huv i)
    have hb (s : ℝ) (hs : z + s • L (u-v) ∈ P) : h z + s * h (L (u-v)) = 0 := by
      have hh := ha _ hs fun i => by
        rw [map_add,map_smul,smul_eq_mul,he,mul_zero,add_zero]
        exact hf i
      rwa [map_add,map_smul,smul_eq_mul] at hh
    obtain ⟨t,ht,hd⟩ := hmove (u-v) (sub_ne_zero.mpr hne)
    apply hz
    linarith only [hb t ht,hb (2*t) hd]
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq
    (Module.finrank_fintype_fun_eq_card ℝ)

theorem marked_rank_obstruction (F : ι → E →ₗ[ℝ] ℝ) (L : Vec n →ₗ[ℝ] E)
    (hactive : ∀ y ∈ body n, y ≠ mark → z + L (y - mark) ∈ P)
    (ha : ∀ p ∈ P, (∀ i, F i p ≤ 0) → h p = 0)
    (hf : ∀ i, F i z ≤ 0) (hz : h z ≠ 0) : n ≤ Fintype.card ι := by
  have hm (v : Vec n) (hv : v ≠ 0) : ∃ t : ℝ, z + t • L v ∈ P ∧ z + (2*t) • L v ∈ P := by
    have he (t : ℝ) (ht : t ≠ 0) (hy : mark + t • v ∈ body n) : z + t • L v ∈ P := by
      have hn : mark + t • v ≠ mark := by
        intro heq
        exact smul_ne_zero ht hv (add_eq_left.mp heq)
      have hh := hactive _ hy hn
      rwa [add_sub_cancel_left,map_smul] at hh
    obtain ⟨t,ht,h1,h2⟩ := two_steps hv
    exact ⟨t,he t ht h1,he _ (mul_ne_zero two_ne_zero ht) h2⟩
  simpa only [Vec,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    rank_obstruction F L hm ha hf hz

end TangentChains.Marked
