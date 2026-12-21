import CayleyGame.Card

/-!
# Normalizer rigidity from self-adjoint conjugation

For a normalizing element h and an involution x in the exceptional
Sylow subgroup, the commutator z=[h,x] must be fixed under h.
Consequently h² fixes x. An odd power of h belongs to the abelian
Sylow subgroup, so h itself fixes x.
-/

namespace CayleyGame

open scoped commutatorElement
open Subgroup

variable {G : Type*} [Group G]

lemma BinaryLaw.fixes_commutator (b : BinaryLaw G) (h x : G)
    (hs : ⁅h,x⁆ ^ 2 = 1) (ht : (h * ⁅h,x⁆ * h⁻¹ * ⁅h,x⁆) ^ 2 = 1) :
    h * ⁅h,x⁆ * h⁻¹ = ⁅h,x⁆ := by
  have he := b.conjugate_comm h x h
  set z := ⁅h,x⁆
  by_cases hn : z = 1
  · simp [hn]
  have hn' : h * z * h⁻¹ ≠ 1 := by
    intro e
    apply hn
    calc
      z = h⁻¹ * (h*z*h⁻¹) * h := by group
      _ = 1 := by rw [e]; group
  have hs' : (h*z*h⁻¹)^2 = 1 := by
    calc
      _ = h * z^2 * h⁻¹ := by simp [pow_two, mul_assoc]
      _ = 1 := by rw [hs]; group
  by_contra hne
  have hz := b.distinct hs' hs ht hn' hn hne
  rw [ArrayLaw.skew, he, sub_self] at hz
  exact zero_ne_one hz

variable [Finite G]

lemma odd_normalizer_power (P : Sylow 2 G) {h : G} (hh : h ∈ normalizer (P : Set G)) :
    ∃ k : ℕ, h^(2*k+1) ∈ P := by
  let N := normalizer (P : Set G)
  let R := (P : Subgroup G).subgroupOf N
  have ho : Odd R.index := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun hd => P.not_dvd_index
      (hd.trans (relIndex_dvd_index_of_le (le_normalizer (H := (P : Subgroup G)))))
  obtain ⟨k, hk⟩ := ho
  refine ⟨k, ?_⟩
  rw [← hk]
  haveI : R.Normal := normal_in_normalizer (H := (P : Subgroup G))
  exact R.pow_index_mem (⟨h, hh⟩ : N)


theorem BinaryLaw.normalizer_le (b : BinaryLaw G) (P : Sylow 2 G) (hn : ¬ IsCyclic P) :
    normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  let br := b.restrict (P : Subgroup G)
  letI : IsMulCommutative P := br.commutative P.2
  letI : CommGroup P := CommGroup.ofIsMulCommutative
  have sq (x : G) (hx : x ∈ P) : x^2 = 1 :=
    congrArg (P : Subgroup G).subtype (br.square_one P.2 hn ⟨x, hx⟩)
  intro h hh
  refine mem_centralizer_iff.mpr fun x hx => ?_
  have hc (y : G) (hy : y ∈ P) : h*y*h⁻¹ ∈ P := (mem_normalizer_iff.mp hh y).mp hy
  have hz : ⁅h,x⁆ ∈ P := (P : Subgroup G).mul_mem (hc x hx) ((P : Subgroup G).inv_mem hx)
  have he := b.fixes_commutator h x (sq _ hz) (sq _ ((P : Subgroup G).mul_mem (hc _ hz) hz))
  have h2 : Commute (h^2) x := by
    have H : h^2*x*(h^2)⁻¹ = (h*⁅h,x⁆*h⁻¹)*⁅h,x⁆*x := by
      simp only [commutatorElement_def, pow_two]
      group
    rw [he, ← pow_two, sq _ hz, one_mul] at H
    exact mul_inv_eq_iff_eq_mul.mp H
  obtain ⟨k, hk⟩ := odd_normalizer_power P hh
  have hodd : Commute (h^(2*k+1)) x :=
    congrArg (P : Subgroup G).subtype (mul_comm (⟨_, hk⟩ : P) (⟨_, hx⟩ : P))
  have hfinal := (h2.pow_left k).inv_left.mul_left hodd
  rw [← pow_mul, pow_succ, inv_mul_cancel_left] at hfinal
  exact hfinal.symm.eq

end CayleyGame
