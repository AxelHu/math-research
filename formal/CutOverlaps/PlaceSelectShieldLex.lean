import CutOverlaps.PlaceSelectShieldHit
import Mathlib.Data.Prod.Lex

/-! Count selected guards inside the full space of slot choices. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

namespace Context
variable {r : Context φ I}
namespace Reserve
omit [Fintype A]
variable (a : r.Reserve)
    {m k : ℕ}
open Line CollisionSum AnalyticOverlaps.Guard
variable {d l : ℕ}
local notation "Z" => Row (Word a.S.A l) d
local notation "Y" => Fin d ×ₗ Fin l

def positions (d l : ℕ) : Row (Word a.S.A l) d ≃ ((Fin d ×ₗ Fin l) → a.S.A) where
  toFun x p := x (ofLex p).1 (ofLex p).2
  invFun f i j := f (toLex (i,j))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty A] in
theorem mass (x : Z) :
    wordLaw (Iid.weight a.S.ν (n := l)) d x = flat x := by
  simp only [wordLaw,Iid.weight,a.S.fair,flat,Row,Word,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Finset.prod_const,Finset.card_univ,inv_pow]

def factor := Real.exp (-a.c/4)

omit [Nonempty A] in
theorem positive : 0 ≤ a.factor := (Real.exp_pos _).le

omit [Nonempty A] in
theorem decay : a.factor < 1 := by
  unfold factor
  exact Real.exp_lt_one_iff.mpr (by linarith [a.pay])

omit [Nonempty A] in
theorem exponent (s : ℕ) :
    Real.exp (-(((s*l:ℕ):ℝ)*a.c)/2) = (a.factor^l)^(2*s) := by
  unfold factor
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
  push_cast
  congr 1
  ring

open Finset

theorem test_set (E : Z → Prop) (s : Finset (Fin d))
    (ok : ∀ i ∈ s, ∀ j : Fin l, ∃ p q u v, a.Hit (a.positions d l) E (toLex (i,j)) m k p q u v) :
    prob (wordLaw (Iid.weight a.S.ν (n := l)) d) E ≤ (a.factor^l)^(2*s.card) := by
  let g := (s ×ˢ (Finset.univ : Finset (Fin l))).map (toLex : Fin d × Fin l ≃ Y).toEmbedding
  have card : g.card = s.card*l := by simp [g]
  have eq : prob (wordLaw (Iid.weight a.S.ν (n := l)) d) E = probability flat E := by
    simp only [prob,probability,a.mass,Finset.sum_filter,mul_ite,mul_one,mul_zero]
  rw [eq,←a.exponent,←card]
  apply suppress (a.positions d l) (Classical.arbitrary a.S.A) a.prices g
  intro j hj
  obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_map.mp hj
  obtain ⟨p,q,u,v,h⟩ := ok i (mem_product.mp hx).1 x
  obtain ⟨P,Q,marked⟩ := a.marked _ h
  exact ⟨P,Q,k,marked⟩

theorem test_numbered (E : Z → Prop) (S : Finset ℕ)
    (named : ∀ x, E x → ∀ w ∈ S, ∃ i : Fin d, i.val+1 = w)
    (ok : ∀ i : Fin d, i.val+1 ∈ S → ∀ j : Fin l,
      ∃ p q u v, a.Hit (a.positions d l) E (toLex (i,j)) m k p q u v) :
    prob (wordLaw (Iid.weight a.S.ν (n := l)) d) E ≤ (a.factor^l)^(2*S.card) := by
  by_cases nonempty : ∃ x, E x
  · obtain ⟨x,hx⟩ := nonempty
    let s := Finset.univ.filter fun i : Fin d => i.val+1 ∈ S
    have eq : s.image (fun i => i.val + 1) = S := by
      ext w
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      intro hw
      obtain ⟨i,rfl⟩ := named x hx w hw
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hw⟩,rfl⟩
    have card : s.card = S.card := by
      rw [←eq,card_image_of_injective _ (fun i j h => Fin.ext (Nat.add_right_cancel h))]
    rw [←card]
    exact a.test_set E s (fun i hi => ok i (mem_filter.mp hi).2)
  push Not at nonempty
  simp only [prob,nonempty,if_false,mul_zero,sum_const_zero]
  exact pow_nonneg (pow_nonneg a.positive _) _

end Reserve
end Context

end CutOverlaps.History.Sets.Shield
