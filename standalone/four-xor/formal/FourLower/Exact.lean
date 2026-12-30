module

public import FourLower.Chirp

@[expose] public section

/-!
# Exact two-test optimization of a quadratic kernel

The mixed second derivative is exp(-F), in the additive multiplier
convention of FourGame. The square of the optimum is the reciprocal
of the order of the left image of F. Quadratic phases attain it.
-/

noncomputable section

namespace FourLower

open Finset FourGame FourAnalysis
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
    {R S : X →+ W} {q : X → ℂ}
    (h : Coordinates R S) (hq : Quadratic q) (F : Pairing W)
    (he : ∀ x y, polar hq (h.lift x) (h.symm.lift y) = -F x y)

include he

theorem mixed_value (x y : W) : mixed h q y x = phase (-F x y) := by
  rw [← phase_mixed h hq, he]

theorem left_radical : radical h.symm hq = F.ker := by
  ext x
  change (∀ y, mixed h.symm q x y = 1) ↔ F x = 0
  simp only [mixed_symm h, mixed_value h hq F he, phase_eq_one, neg_eq_zero]
  exact ⟨fun heq => AddMonoidHom.ext heq,fun hz y => DFunLike.congr_fun hz y⟩

theorem density [Fintype W] :
    (radicalSize h q : ℝ) / Fintype.card W = (Nat.card (Set.range F) : ℝ)⁻¹ := by
  have hi : F.ker.index = Nat.card (Set.range F) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange F).toEquiv
  have hn : (Nat.card F.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← radicalSize_symm h hq, radicalSize_eq _ hq, left_radical h hq F he,
    ← Nat.card_eq_fintype_card, ← F.ker.card_mul_index, hi, Nat.cast_mul,
    div_mul_eq_div_div, div_self hn, one_div]

variable [Fintype X] [Fintype W]

theorem attain_two :
    ∃ r s : W → ℂ, Quadratic r ∧ Quadratic s ∧
      ‖𝔼 z, r (R z) * (q z * s (S z))‖ =
        Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹) := by
  obtain ⟨g,j,hg,hj,ho⟩ := complete_square F
  let r := fun x => g x * conj (q (h.lift x))
  let s := fun y => j y * conj (q (h.symm.lift y))
  refine ⟨r,s,hg.mul (hq.comp h.lift).conj,hj.mul (hq.comp h.symm.lift).conj,?_⟩
  have hv (y : W) : h.symm.lift y = h.pair.symm (0,y) := by
    apply h.pair.injective
    rw [h.pair.apply_symm_apply,h.coords,h.symm.first_lift,h.symm.second_lift]
  have hv' (x : W) : h.lift x = h.pair.symm (x,0) := rfl
  have hab (x y : W) :
      r (R (h.pair.symm (x,y))) * (q (h.pair.symm (x,y)) * s (S (h.pair.symm (x,y)))) *
        q 0 = g x * (phase (-F x y) * j y) := by
    rw [h.fst, h.snd, ← mixed_value h hq F he, mixed_formula]
    simp only [r,s,hv,hv',map_mul]
    ring
  have hmul (z : ℂ) : ‖z‖ = ‖z * q 0‖ := by rw [norm_mul, hq.1, mul_one]
  rw [← ho, hmul, expect_mul,
    h.expand (fun z => r (R z) * (q z * s (S z)) * q 0)]
  simp only [hab]

theorem exact_two :
    IsGreatest {v : ℝ | ∃ r s : W → ℂ, Bounded r ∧ Bounded s ∧
      ‖𝔼 z, r (R z) * (q z * s (S z))‖ = v}
      (Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹)) := by
  obtain ⟨r,s,hr,hs,ho⟩ := attain_two h hq F he
  refine ⟨⟨r,s,hr.bounded,hs.bounded,ho⟩,?_⟩
  rintro _ ⟨g,j,hg,hj,rfl⟩
  exact Real.le_sqrt_of_sq_le ((two_bound h hq hg hj).trans_eq (density h hq F he))

end FourLower
