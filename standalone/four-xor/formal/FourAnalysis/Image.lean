module

public import FourAnalysis.Angle

@[expose] public section

/-!
# Reading the mixed rank from an image size

The two radicals have equal cardinalities. Either orientation of the
mixed pairing can therefore be used for an algebraic image bound.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W Y : Type*} [AddCommGroup X] [AddCommGroup W] [AddCommGroup Y]
  {R S : X →+ W} {q : X → ℂ}

lemma mixed_symm (h : Coordinates R S) (q : X → ℂ) (k t : W) :
    mixed h.symm q t k = mixed h q k t :=
  second_comm q _ _ _

section Finite
variable [Fintype W]

open scoped Classical in
lemma mixed_mean (h : Coordinates R S) (hq : Quadratic q) (k : W) :
    (𝔼 t, mixed h q k t) = if InRadical h q k then 1 else 0 := by
  by_cases hk : InRadical h q k
  · rw [ite_eq_left hk]
    unfold InRadical at hk
    simp only [hk, Fintype.expect_const]
  rw [ite_eq_right hk]
  obtain ⟨u, hu⟩ := not_forall.mp hk
  have he := mean_shift (mixed h q k) u
  simp only [mixed_add_right h hq, ← expect_mul] at he
  by_contra hn
  exact hu (mul_left_cancel₀ hn (he.trans (mul_one _).symm))

lemma radical_mean (h : Coordinates R S) (hq : Quadratic q) :
    (𝔼 k, 𝔼 t, mixed h q k t) = (radicalSize h q : ℂ) / Fintype.card W := by
  classical
  simp_rw [mixed_mean h hq]
  simp only [Fintype.expect_eq_sum_div_card, radicalSize, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma radicalSize_symm (h : Coordinates R S) (hq : Quadratic q) :
    radicalSize h.symm q = radicalSize h q := by
  have he : (radicalSize h.symm q : ℂ) / Fintype.card W =
      (radicalSize h q : ℂ) / Fintype.card W := by
    rw [← radical_mean h.symm hq, ← radical_mean h hq, expect_comm]
    exact expect_congr rfl (fun k _ => expect_congr rfl (fun t _ => mixed_symm h q k t))
  have hn : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact Nat.cast_injective (R := ℂ) ((div_left_inj₀ hn).mp he)

lemma rank_symm (h : Coordinates R S) (hq : Quadratic q) (ρ : ℕ) :
    RankAtLeast h.symm q ρ ↔ RankAtLeast h q ρ := by
  rw [RankAtLeast, RankAtLeast, radicalSize_symm h hq]

lemma rank_iff_image (h : Coordinates R S) (hq : Quadratic q)
    (f : W →+ Y) (he : ∀ k, InRadical h q k ↔ f k = 0) (ρ : ℕ) :
    RankAtLeast h q ρ ↔ 2 ^ ρ ≤ Nat.card (Set.range f) := by
  have hk : radical h hq = f.ker := by
    ext k
    exact he k
  have hr : f.ker.index = Nat.card (Set.range f) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [RankAtLeast, radicalSize_eq h hq, hk, ← Nat.card_eq_fintype_card,
    ← f.ker.card_mul_index, hr, Nat.mul_le_mul_left_iff (by exact Nat.card_pos)]

lemma rank_iff_image_left (h : Coordinates R S) (hq : Quadratic q)
    (f : W →+ Y) (he : ∀ t, (∀ k, mixed h q k t = 1) ↔ f t = 0) (ρ : ℕ) :
    RankAtLeast h q ρ ↔ 2 ^ ρ ≤ Nat.card (Set.range f) := by
  rw [← rank_symm h hq]
  apply rank_iff_image h.symm hq f _ ρ
  intro t
  unfold InRadical
  simp_rw [mixed_symm h q]
  exact he t

/-- A nondegenerate pairing on the output converts the matrix image to the
mixed rank. The image map acts on R, the first of the remaining readouts. -/
theorem rank_of_pairing (h : Coordinates R S) (hq : Quadratic q)
    (f : W →+ Y) (J : Y → W → UnitAddCircle)
    (hJ : ∀ y, (∀ k, J y k = 0) ↔ y = 0)
    (he : ∀ t k, polar hq (h.lift t) (h.symm.lift k) = J (f t) k)
    {ρ : ℕ} (hρ : 2 ^ ρ ≤ Nat.card (Set.range f)) : RankAtLeast h q ρ := by
  refine (rank_iff_image_left h hq f ?_ ρ).mpr hρ
  intro t
  simp only [← phase_mixed h hq, he, phase_eq_one]
  exact hJ _

end Finite
end
end FourAnalysis
