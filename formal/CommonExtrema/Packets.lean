import CommonExtrema.Profile
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# The finite part of the cut calculation

All densities are relative to independent, uniform packets. The later
choice of a coupling can depend on both earlier digits. The product
still has uniform marginals. Right-minus-left tables are a special
case, including the pair of coarse and fine modular differences.
-/

open Finset
noncomputable section

namespace CommonExtrema

universe u v

structure Table (A : Type u) [Fintype A] where
  val : A → A → ℝ
  pos : ∀ a b, 0 < val a b
  rows : ∀ a, ∑ b, val a b = Fintype.card A
  cols : ∀ b, ∑ a, val a b = Fintype.card A

namespace Table

variable {A : Type u} [Fintype A] {B : Type v} [Fintype B]

def free (A : Type u) [Fintype A] : Table A where
  val _ _ := 1
  pos _ _ := one_pos
  rows _ := by simp
  cols _ := by simp

/-- The continuation may depend on the entire preceding pair. -/
def append (K : Table A) (next : A → A → Table B) : Table (A × B) where
  val x y := K.val x.1 y.1 * (next x.1 y.1).val x.2 y.2
  pos x y := mul_pos (K.pos _ _) ((next _ _).pos _ _)
  rows x := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Table.rows]
    rw [← Finset.sum_mul, K.rows, Fintype.card_prod, Nat.cast_mul]
  cols y := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Table.cols]
    rw [← Finset.sum_mul, K.cols, Fintype.card_prod, Nat.cast_mul]

def weight (K : Table A) (x y : A) := K.val x y / (Fintype.card A : ℝ)^2

theorem uniform_left (K : Table A) (x : A) :
    ∑ y, K.weight x y = 1 / (Fintype.card A : ℝ) := by
  letI : Nonempty A := ⟨x⟩
  have h : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold weight
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, K.rows]
  field_simp

theorem uniform_right (K : Table A) (y : A) :
    ∑ x, K.weight x y = 1 / (Fintype.card A : ℝ) := by
  letI : Nonempty A := ⟨y⟩
  have h : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold weight
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, K.cols]
  field_simp

theorem weight_sum [Nonempty A] (K : Table A) :
    ∑ x, ∑ y, K.weight x y = 1 := by
  have h : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [K.uniform_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Integrating over both later packets restores the initial joint table. -/
theorem append_prefix [Nonempty B] (K : Table A) (next : A → A → Table B) (a b : A) :
    ∑ x : B, ∑ y : B, (K.append next).weight (a,x) (b,y) = K.weight a b := by
  have hh : ∀ x y, (K.append next).weight (a,x) (b,y) =
      K.weight a b * (next a b).weight x y := by
    intro x y
    simp only [weight,append,Fintype.card_prod,Nat.cast_mul,mul_pow]
    rw [div_mul_div_comm]
  simp only [hh, ← Finset.mul_sum, weight_sum, mul_one]

variable [AddGroup A]

def differenceTable (W : A → ℝ) (hp : ∀ a, 0 < W a)
    (hn : ∑ a, W a = Fintype.card A) : Table A where
  val x y := W (y-x)
  pos _ _ := hp _
  rows x := ((Equiv.subRight x).sum_comp W).trans hn
  cols y := ((Equiv.subLeft y).sum_comp W).trans hn

/-- At a fixed left or right packet the table entries have exactly
the same empirical distribution as the list of differences. -/
theorem difference_probe (W : A → ℝ) (hp : ∀ a, 0 < W a)
    (hn : ∑ a, W a = Fintype.card A) (φ : ℝ → ℝ) (a : A) :
    let K := differenceTable W hp hn
    (∑ b, φ (K.val a b)) = (∑ z, φ (W z)) ∧
    (∑ b, φ (K.val b a)) = (∑ z, φ (W z)) :=
  ⟨(Equiv.subRight a).sum_comp (φ ∘ W), (Equiv.subLeft a).sum_comp (φ ∘ W)⟩

variable [DecidableEq A]

def ordinaryValue (success : Finset A) (u v : ℝ) (a : A) : ℝ :=
  if a ∈ success then u else v

omit [AddGroup A] in
theorem ordinary_sum (success : Finset A) (u v : ℝ) :
    ∑ a, ordinaryValue success u v a =
      success.card * u + ((Fintype.card A : ℝ) - success.card) * v := by
  have hh (a : A) : ordinaryValue success u v a =
      (if a ∈ success then u-v else 0) + v := by
    by_cases ha : a ∈ success <;> simp [ordinaryValue,ha]
  simp only [hh,Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem Finset.univ success (fun _ => u-v), Finset.univ_inter]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The failure weight is forced by the success size. -/
def ordinary (success : Finset A) {α u : ℝ}
    (hc : (success.card : ℝ) = α * Fintype.card A)
    (hu : 0 < u) (ha : α < 1) (hl : α*u < 1) : Table A :=
  differenceTable (ordinaryValue success u ((1-α*u)/(1-α)))
    (fun a => by
      unfold ordinaryValue
      split
      · exact hu
      · exact div_pos (sub_pos.mpr hl) (sub_pos.mpr ha))
    (by
      rw [ordinary_sum,hc]
      have h : 0 < 1-α := sub_pos.mpr ha
      field_simp
      ring)

/-- The same success event has size α under the independent law
and size α u in a fixed row of the actual joint law. -/
theorem ordinary_success (success : Finset A) {α u : ℝ}
    (hc : (success.card : ℝ) = α * Fintype.card A)
    (hu : 0 < u) (ha : α < 1) (hl : α*u < 1) (a : A) :
    let K := ordinary success hc hu ha hl
    (∑ b : A, if b-a ∈ success then (1:ℝ) else 0) = α * Fintype.card A ∧
    (∑ b : A, if b-a ∈ success then K.val a b else 0) = α*u * Fintype.card A := by
  let f := fun z : A => if z ∈ success then (1:ℝ) else 0
  have h : ∑ b : A, f (b-a) = α * Fintype.card A := by
    calc
      _ = ∑ z, f z := (Equiv.subRight a).sum_comp f
      _ = _ := by
        unfold f
        rw [Finset.sum_ite_mem Finset.univ success (fun _ => (1:ℝ)), Finset.univ_inter]
        simpa using hc
  refine ⟨h, ?_⟩
  let K := ordinary success hc hu ha hl
  have he (b : A) : (if b-a ∈ success then K.val a b else 0) = u * f (b-a) := by
    by_cases hb : b-a ∈ success <;> simp [K,ordinary,differenceTable,ordinaryValue,hb,f]
  change (∑ b : A, if b-a ∈ success then K.val a b else 0) = _
  simp only [he, ← Finset.mul_sum, h]
  ring

end Table
end CommonExtrema
