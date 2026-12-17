import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
Rank accounting for the weighted finite cut. In the domain of the
restricted differential, W and T are its intersections with the
coordinate spaces of S and its complement. The differentiable-family
argument of the paper supplies the hypothesis on the kernel.
-/

open Module Submodule
namespace MultiplicativeConvolutions

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ V]

theorem rank_loss (L : V →ₗ[ℝ] E) (W : Submodule ℝ V)
    (h : L.ker ≤ W) :
    finrank ℝ L.range + finrank ℝ W =
    finrank ℝ (W.map L) + finrank ℝ V := by
  have he := (comapSubtypeEquivOfLe h).finrank_eq
  have hn := (L.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, he] at hn
  have hn' := L.finrank_range_add_finrank_ker
  omega

/-- Each omitted weight is at most one, and the dimension loss on
the omitted side is paid for by a gain in differential rank. -/
theorem weighted_cut {ι : Type*} [DecidableEq ι] (L : V →ₗ[ℝ] E)
    (W T : Submodule ℝ V) (h : L.ker ≤ W) (hd : Disjoint W T)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (hcard : (J \ I).card ≤ finrank ℝ T)
    (w : ι → ℝ) (hw : ∀ i ∈ J, w i ≤ 1) (R : ℝ)
    (hI : ∑ i ∈ I, w i ≤ R) :
    (finrank ℝ (W.map L) : ℝ) + ∑ i ∈ J, w i ≤
      finrank ℝ L.range + R := by
  have hb := W.finrank_sup_add_finrank_inf_eq T
  rw [hd.eq_bot,finrank_bot,add_zero] at hb
  have hc : (J \ I).card + finrank ℝ (W.map L) ≤ finrank ℝ L.range := by
    have hf := (W ⊔ T : Submodule ℝ V).finrank_le
    have hr := rank_loss L W h
    omega
  have hsum : ∑ i ∈ J \ I, w i ≤ ((J \ I).card : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ))
      (fun i hi => hw i (Finset.mem_sdiff.mp hi).1)).trans ?_
    simp
  have hc' : ((J \ I).card : ℝ) + finrank ℝ (W.map L) ≤ finrank ℝ L.range := by
    exact_mod_cast hc
  rw [← Finset.sum_sdiff hIJ]
  linarith

end MultiplicativeConvolutions
