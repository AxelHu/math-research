import CayleyGame.Commutators
import Mathlib.GroupTheory.PGroup

/-! # The normalized binary law forces every finite 2-subgroup to be abelian -/

namespace CayleyGame

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

lemma two_involution [Finite G] [Nontrivial G] (hp : IsPGroup 2 G) :
    ∃ x : G, x ^ 2 = 1 ∧ x ≠ 1 := by
  have hd : 2 ∣ Nat.card G := hp.card_eq_or_dvd.resolve_left (by
    intro h
    have hh := (Nat.card_eq_one_iff_unique.mp h).1
    exact not_nontrivial_iff_subsingleton.mpr hh inferInstance)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  exact ⟨x, orderOf_eq_prime_iff.mp hx⟩

lemma central_commutator [Finite G] (hp : IsPGroup 2 G) (hn : center G ≠ ⊤) :
    ∃ x y : G, ⁅x,y⁆ ∈ center G ∧ ⁅x,y⁆ ^ 2 = 1 ∧ ⁅x,y⁆ ≠ 1 := by
  let Z := center G
  letI : Nontrivial (G ⧸ Z) := QuotientGroup.nontrivial_iff.mpr hn
  let hq := hp.to_quotient Z
  letI := hq.center_nontrivial
  obtain ⟨z, hz, hz'⟩ := two_involution (hq.to_subgroup (center (G ⧸ Z)))
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z z.val
  have hx' : x ∉ center G := fun h => hz' (Subtype.ext
    (hx.symm.trans ((QuotientGroup.eq_one_iff x).mpr h)))
  have hs : x ^ 2 ∈ center G := by
    change x ^ 2 ∈ Z
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow, hx]
    exact congrArg Subtype.val hz
  rw [mem_center_iff] at hx'
  push Not at hx'
  obtain ⟨y, hy⟩ := hx'
  have hc : ⁅x,y⁆ ∈ center G := by
    change ⁅x,y⁆ ∈ Z
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement, hx,
      commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp z.2 _).symm
  refine ⟨x, y, hc, ?_, mt commutatorElement_eq_one_iff_mul_comm.mp (Ne.symm hy)⟩
  have he : ⁅x^2,y⁆ = x * ⁅x,y⁆ * x⁻¹ * ⁅x,y⁆ := by
    simp only [commutatorElement_def, pow_two]
    group
  rw [mem_center_iff.mp hc x, mul_inv_cancel_right, ← pow_two] at he
  exact he.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hs y).symm)

theorem BinaryLaw.commutative [Finite G] (b : BinaryLaw G) (hp : IsPGroup 2 G) :
    IsMulCommutative G := by
  by_cases h : center G = ⊤
  · exact ⟨⟨fun x y => mem_center_iff.mp (h.ge (mem_top y)) x⟩⟩
  obtain ⟨x, y, hc, hs, hn⟩ := central_commutator hp h
  have h0 := b.central_comm x y (mem_center_iff.mp hc)
  rw [b.diag _ hs hn] at h0
  exact (one_ne_zero h0).elim

def BinaryLaw.restrict (b : BinaryLaw G) (P : Subgroup G) : BinaryLaw P where
  toArrayLaw := b.pull P.subtype
  diag x h hn := b.diag x (congrArg P.subtype h) (fun he => hn (Subtype.ext he))

end CayleyGame
