import DistinctPressure.PressureWeights
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Distinct products of a finite alphabet in a possibly noncommutative
monoid. Finset multiplication takes an image, so multiple factorizations
weigh the product only once. The lower bound is needed only for
prepending one generator. -/

noncomputable section
namespace DistinctPressure.Pressure
open Finset
open scoped Classical Pointwise

variable {α : Type*} [Monoid α]

/-- The analytic inputs for a multiplicative scale, such as the Lipschitz
constant on the interval. The scale may vanish away from the alphabet powers. -/
structure System (α : Type*) [Monoid α] where
  letters : Finset α
  nonempty : letters.Nonempty
  scale : α → ℝ
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  hi_lt : hi < 1
  unit_scale : scale 1 = 1
  generator_upper : ∀ a ∈ letters, scale a ≤ hi
  prepend_lower : ∀ a ∈ letters, ∀ x, lo * scale x ≤ scale (a * x)
  submult : ∀ x y, scale (x * y) ≤ scale x * scale y

namespace System

variable (S : System α)

/-- Each distinct product map occurs once, with its spellings identified. -/
def maps (n : ℕ) : Finset α := S.letters ^ n

theorem maps_nonempty (n : ℕ) : (S.maps n).Nonempty := S.nonempty.pow

theorem maps_card (n : ℕ) : (S.maps n).card ≤ S.letters.card ^ n :=
  Finset.card_pow_le

theorem maps_add (m n : ℕ) : S.maps (m+n) = S.maps m * S.maps n :=
  pow_add S.letters m n

theorem maps_words {n : ℕ} {x : α} :
    x ∈ S.maps n ↔ ∃ f : Fin n → ↥S.letters, (List.ofFn fun i => (f i).val).prod = x :=
  Finset.mem_pow

theorem lo_le_hi : S.lo ≤ S.hi := by
  obtain ⟨a, ha⟩ := S.nonempty
  exact (show S.lo ≤ S.scale a by simpa [S.unit_scale] using S.prepend_lower a ha 1).trans
    (S.generator_upper a ha)

theorem hi_pos : 0 < S.hi := S.lo_pos.trans_le S.lo_le_hi

theorem lo_lt : S.lo < 1 := S.lo_le_hi.trans_lt S.hi_lt

theorem scale_bounds {n : ℕ} {x : α} (hx : x ∈ S.maps n) :
    S.lo ^ n ≤ S.scale x ∧ S.scale x ≤ S.hi ^ n := by
  induction n generalizing x with
  | zero =>
    have h : x = 1 := Finset.mem_one.mp (by simpa only [maps, pow_zero] using hx)
    simp [h, S.unit_scale]
  | succ n ih =>
    rw [maps, pow_succ'] at hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨hl, hu⟩ := ih hy
    constructor
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hl S.lo_pos.le).trans (S.prepend_lower a ha y)
    · rw [pow_succ']
      exact (S.submult a y).trans (mul_le_mul (S.generator_upper a ha) hu
        ((pow_nonneg S.lo_pos.le n).trans hl) S.hi_pos.le)

theorem scale_pos {n : ℕ} {x : α} (hx : x ∈ S.maps n) : 0 < S.scale x :=
  (pow_pos S.lo_pos n).trans_le (S.scale_bounds hx).1

theorem scale_le_one {n : ℕ} {x : α} (hx : x ∈ S.maps n) : S.scale x ≤ 1 :=
  (S.scale_bounds hx).2.trans (pow_le_one₀ S.hi_pos.le S.hi_lt.le)

def Z (s : ℝ) (n : ℕ) : ℝ := part (S.maps n) S.scale s

theorem Z_pos (s : ℝ) (n : ℕ) : 0 < S.Z s n :=
  part_pos (S.maps_nonempty n) (fun _ h => S.scale_pos h) s

theorem weight_le_Z {n : ℕ} {x : α} (hx : x ∈ S.maps n) (s : ℝ) :
    S.scale x ^ s ≤ S.Z s n :=
  Finset.single_le_sum (f := fun x => S.scale x ^ s)
    (fun _ h => (Real.rpow_pos_of_pos (S.scale_pos h) s).le) hx

theorem Z_lower {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (S.lo ^ n) ^ s ≤ S.Z s n := by
  obtain ⟨x, hx⟩ := S.maps_nonempty n
  exact (Real.rpow_le_rpow (pow_nonneg S.lo_pos.le n) (S.scale_bounds hx).1 hs).trans
    (S.weight_le_Z hx s)

theorem Z_le_card {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    S.Z s n ≤ (S.letters.card : ℝ) ^ n := by
  calc
    _ ≤ ∑ _x ∈ S.maps n, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro x hx
      simpa using Real.rpow_le_rpow (S.scale_pos hx).le (S.scale_le_one hx) hs
    _ = ((S.maps n).card : ℝ) := by simp
    _ ≤ (S.letters.card : ℝ) ^ n := by exact_mod_cast S.maps_card n

/-- A product can have many preimages in the rectangle. For each nonempty
fiber, the sum of pair weights dominates its single product weight. -/
theorem Z_submultiplicative {s : ℝ} (hs : 0 ≤ s) (m n : ℕ) :
    S.Z s (m+n) ≤ S.Z s m * S.Z s n := by
  let A := S.maps m ×ˢ S.maps n
  let f (p : α × α) := p.1 * p.2
  let w (p : α × α) := S.scale p.1 ^ s * S.scale p.2 ^ s
  have hmap : ∀ p ∈ A, f p ∈ S.maps (m+n) := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    rw [maps_add]
    exact mem_mul.mpr ⟨p.1, hx, p.2, hy, rfl⟩
  have hw : ∀ p ∈ A, 0 ≤ w p := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact mul_nonneg (Real.rpow_nonneg (S.scale_pos hx).le s)
      (Real.rpow_nonneg (S.scale_pos hy).le s)
  calc
    _ ≤ ∑ z ∈ S.maps (m+n), ∑ p ∈ A with f p = z, w p := by
      refine sum_le_sum ?_
      intro z hz
      have hz' := hz
      rw [maps_add] at hz'
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz'
      have hxy : (x,y) ∈ A.filter (fun p => f p = x*y) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, rfl⟩
      calc
        _ ≤ (S.scale x * S.scale y) ^ s :=
          Real.rpow_le_rpow (S.scale_pos hz).le (S.submult x y) hs
        _ = w (x,y) := Real.mul_rpow (S.scale_pos hx).le (S.scale_pos hy).le
        _ ≤ _ := single_le_sum (f := w) (fun p h => hw p (mem_filter.mp h).1) hxy
    _ = ∑ p ∈ A, w p := sum_fiberwise_of_maps_to hmap w
    _ = _ := by
      rw [Finset.sum_product]
      simp only [Z, part, w, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

end System
end DistinctPressure.Pressure
