module
public import PriceImaginary.Translation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rigidity from a collision test

Subtract scalar multiples of one detecting table. At most two scalars
can give zero quadratic discrepancy. For each pair of positive rows and
each readout, exactly one scalar makes the two letters agree. Intersecting
supports then force equality of the whole rows at one of the two scalars.
A union of two equivalence relations can be universal only if one of them
already is. This proves rigidity without a polynomial divisibility argument
on the vector space of all matched pairs.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Finset

variable {K V H J : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem constant_of_two {α β γ : Type*} [Nonempty α] (x : α → β) (y : α → γ)
    (h : ∀ i j, x i = x j ∨ y i = y j) :
    (∃ a, ∀ i, x i = a) ∨ ∃ b, ∀ i, y i = b := by
  obtain ⟨i⟩ := ‹Nonempty α›
  by_cases hx : ∀ j, x j = x i
  · exact .inl ⟨_, hx⟩
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  have he := (h j i).resolve_left hj
  refine .inr ⟨y i, fun l => ?_⟩
  rcases h l i with hl | hl
  · exact ((h l j).resolve_left (fun h' => hj (h'.symm.trans hl))).trans he
  · exact hl

/-- Scalar readouts of any two nonzero words meet. -/
def Intersecting (E : J → V →ₗ[K] K) : Prop :=
  ∀ v w, (∀ j, E j v = 0 ∨ E j w = 0) → v = 0 ∨ w = 0

/-- Forget the linear structure of each readout. -/
def letters (E : J → V →ₗ[K] K) (j : J) (v : V) : K := E j v

def shifted (x F : H → V) (a : K) (i : H) := x i - a • F i

variable [Fintype H]

/-- Sum of squares of one scalar coefficient on a list of words. -/
def squares (T : V →ₗ[K] K) (x : H → V) : K := ∑ i, (T (x i)) ^ 2

private theorem three_scalars (T : V →ₗ[K] K) (x F : H → V) (a b c : K) :
    (b - c) * squares T (shifted x F a) + (c - a) * squares T (shifted x F b) +
    (a - b) * squares T (shifted x F c) =
      (a - b) * (a - c) * (b - c) * squares T F := by
  unfold squares
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [shifted, map_sub, map_smul, smul_eq_mul]
  ring

private theorem at_most_two (T : V →ₗ[K] K) (x y F G : H → V)
    (hne : squares T F ≠ squares T G) (a b c : K) (hab : a ≠ b)
    (ha : squares T (shifted x F a) = squares T (shifted y G a))
    (hb : squares T (shifted x F b) = squares T (shifted y G b))
    (hc : squares T (shifted x F c) = squares T (shifted y G c)) :
    a = c ∨ b = c := by
  by_contra! h
  have hm := three_scalars T x F a b c
  rw [ha, hb, hc, three_scalars] at hm
  exact hne (mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr h.1)) (sub_ne_zero.mpr h.2)) hm.symm)

variable (E : J → V →ₗ[K] K) (π : J → Equiv.Perm H)

def Paired (x y : H → V) : Prop := ∀ j i, E j (x i) = E j (y (π j i))

/-- The only polynomial input to the rigidity argument. If a matching
has any positive collision, its sum of squares must agree on both sides. -/
def CollisionTest (T : V →ₗ[K] K) : Prop :=
  ∀ x y, Paired E π x y →
    ∀ j i l, i ≠ l → E j (x i) = E j (x l) → squares T x = squares T y

variable {E π}

omit [Fintype H] in
theorem Paired.shift {x y F G : H → V} (h : Paired E π x y)
    (h' : Paired E π F G) (a : K) :
    Paired E π (shifted x F a) (shifted y G a) :=
  fun j i => by simp only [shifted, map_sub, map_smul, h j i, h' j i]

omit [Fintype H] in
private theorem scalar_exists (x F : H → V) {i l : H} (j : J)
    (h : E j (F i) ≠ E j (F l)) :
    ∃ a : K, E j (shifted x F a i) = E j (shifted x F a l) := by
  refine ⟨(E j (x i) - E j (x l)) / (E j (F i) - E j (F l)), ?_⟩
  simp only [shifted, map_sub, map_smul, smul_eq_mul]
  have h₀ := div_mul_cancel₀ (E j (x i) - E j (x l)) (sub_ne_zero.mpr h)
  generalize (E j (x i) - E j (x l)) / (E j (F i) - E j (F l)) = t at h₀ ⊢
  linear_combination -h₀

/-- Rigidity of the matched-table space. The only geometric assumptions
are intersecting supports, a detecting squares test, and the implication
from a collision to vanishing of that test. -/
theorem rigid [Nonempty H] {T : V →ₗ[K] K}
    (hE : Intersecting E) (hc : CollisionTest E π T)
    {F G : H → V} (hp : Paired E π F G) (hn : squares T F ≠ squares T G)
    {x y : H → V} (hx : Paired E π x y) :
    ∃ (t : K) (v : V), translated F G t v = (x,y) := by
  have hin : ∀ j i l, i ≠ l → E j (F i) ≠ E j (F l) :=
    fun j i l hil h => hn (hc _ _ hp j i l hil h)
  let Z (a : K) := squares T (shifted x F a) = squares T (shifted y G a)
  have hit : ∀ j i l, i ≠ l → ∃ a, Z a ∧ E j (shifted x F a i) = E j (shifted x F a l) := by
    intro j i l hil
    obtain ⟨a, ha⟩ := scalar_exists x F j (hin j i l hil)
    exact ⟨a, hc _ _ (hx.shift hp a) j i l hil ha, ha⟩
  have hor : ∃ a b, ∀ c, Z c → a = c ∨ b = c := by
    by_cases hz : ∃ a, Z a
    · obtain ⟨a, ha⟩ := hz
      by_cases hd : ∃ b, Z b ∧ a ≠ b
      · obtain ⟨b, hb, hab⟩ := hd
        exact ⟨a, b, fun c => at_most_two T x y F G hn a b c hab ha hb⟩
      push Not at hd
      exact ⟨a, a, fun c h => .inl (hd c h)⟩
    · exact ⟨0, 0, fun c h => (hz ⟨c,h⟩).elim⟩
  obtain ⟨a, b, hor⟩ := hor
  have hpair : ∀ i l, shifted x F a i = shifted x F a l ∨
      shifted x F b i = shifted x F b l := by
    intro i l
    by_cases hil : i = l
    · exact .inl (by rw [hil])
    rw [← sub_eq_zero, ← sub_eq_zero (a := shifted x F b i)]
    apply hE
    intro j
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero]
    obtain ⟨c, hZ, he⟩ := hit j i l hil
    rcases hor c hZ with e | e
    · exact .inl (e.symm ▸ he)
    · exact .inr (e.symm ▸ he)
  have hconst : ∃ (t : K) (v : V), ∀ i, shifted x F t i = v := by
    rcases constant_of_two _ _ hpair with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact ⟨a,v,hv⟩
    · exact ⟨b,v,hv⟩
  obtain ⟨t,v,hv⟩ := hconst
  have hw : ∀ i, shifted y G t i = v := by
    intro i
    have he : ∀ j, E j (shifted y G t i - v) = 0 := by
      intro j
      have hu := hx.shift hp t j ((π j).symm i)
      rw [Equiv.apply_symm_apply, hv] at hu
      rw [map_sub, ← hu, sub_self]
    exact sub_eq_zero.mp ((hE _ _ (fun j => .inl (he j))).elim id id)
  exact ⟨t, v, Prod.ext (funext fun i => (sub_eq_iff_eq_add.mp (hv i)).symm)
    (funext fun i => (sub_eq_iff_eq_add.mp (hw i)).symm)⟩

end PhasePrices.Imaginary
