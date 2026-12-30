module
public import CommutingLifts.PointedBlocksOrbits

/-!
# The fixed coset and the projection onto the ideal of tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

/-- The only fixed coset modulo the elementwise fixed subgroup is the identity coset. -/
theorem fixed_coset {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hc : n.Coprime (Nat.card G)) (a : MulAut G) (ha : a ^ n = 1)
    {x z : G} (hx : a x = x * z) (hz : a z = z) : z = 1 ∧ a x = x := by
  have hit (j : ℕ) : (a ^ j) x = x * z ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, hx, map_pow, hz, mul_assoc, pow_succ']
  have hn := hit n
  rw [ha, MulAut.one_apply] at hn
  have hz1 : z ^ n = 1 := mul_left_cancel (hn.symm.trans (mul_one x).symm)
  have ho := orderOf_eq_one_iff.mp
    ((hc.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hz1)).eq_one_of_dvd (orderOf_dvd_natCard z))
  exact ⟨ho, by rw [hx, ho, mul_one]⟩

namespace TestIdeal

variable {R : Type*} [Ring R] (J : AddSubgroup R)

/-- A unit for a two-sided ideal inside a finite matrix category. -/
def UnitOn (z : R) : Prop := z ∈ J ∧ ∀ x ∈ J, z * x = x ∧ x * z = x

theorem unique {z z' : R} (hz : UnitOn J z) (hz' : UnitOn J z') : z = z' :=
  (hz'.2 z hz.1).2.symm.trans (hz.2 z' hz'.1).1

theorem central (left : ∀ a x : R, x ∈ J → a * x ∈ J)
    (right : ∀ a x : R, x ∈ J → x * a ∈ J) {z : R} (hz : UnitOn J z) :
    IsIdempotentElem z ∧ ∀ a, Commute z a := by
  refine ⟨(hz.2 z hz.1).1, fun a => ?_⟩
  show z * a = a * z
  exact (hz.2 _ (right a _ hz.1)).2.symm.trans
    ((mul_assoc z a z).trans (hz.2 _ (left a _ hz.1)).1)

/-- Assemble the units from cyclic generators. Here f and g express a retract of their sum.
The e's and c's are the original and cut identities on those generators. -/
theorem assemble (left : ∀ a x : R, x ∈ J → a * x ∈ J)
    (right : ∀ a x : R, x ∈ J → x * a ∈ J)
    {I : Type*} [Fintype I] (f g e c : I → R)
    (he : ∑ i, f i * e i * g i = 1)
    (hc : ∀ i, c i ∈ J)
    (hs : ∀ i x, x ∈ J → e i * x = c i * x ∧ x * e i = x * c i) :
    UnitOn J (∑ i, f i * c i * g i) := by
  refine ⟨J.sum_mem fun i _ => right _ _ (left _ _ (hc i)), fun x hx => ?_⟩
  constructor
  · calc
      _ = (∑ i, f i * e i * g i) * x := by
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        simp only [mul_assoc]
        rw [(hs i _ (left (g i) _ hx)).1]
      _ = x := by rw [he, one_mul]
  · calc
      _ = x * ∑ i, f i * e i * g i := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [(hs i _ (right (f i) _ hx)).2]
      _ = x := by rw [he, mul_one]

theorem image {S : Type*} [Ring S] (F : R →+* S)
    {I : Type*} [Fintype I] (f g e c : I → R)
    (he : ∑ i, f i * e i * g i = 1) (h : ∀ i, F (c i) = F (e i)) :
    F (∑ i, f i * c i * g i) = 1 := by
  simpa only [map_sum, map_mul, map_one, h] using congrArg F he

end TestIdeal

end PointedBlocks

end
end CommutingLifts
