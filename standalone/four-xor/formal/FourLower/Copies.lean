module

public import FourLower.Local

@[expose] public section

/-!
# The sum of independent uniform inputs

When the target depends only on the sum, every one-copy test lifts to
a test of the same value. Conversely, averaging over a shift of one
coordinate slices any tuple test into one-copy tests.
-/

noncomputable section

namespace FourLower

open Finset FourAnalysis
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] (I : Type*) [Fintype I]

def copies (A : X →+ W) : (I → X) →+ I → W := A.compLeft I

def total (X : Type*) [AddCommGroup X] : (I → X) →+ X :=
  AddMonoidHom.mk' (fun x => ∑ i, x i) (by intro x y; simp only [Pi.add_apply,sum_add_distrib])

def summed (q : X → ℂ) (x : I → X) := q (total I X x)

def repeated (q : X → ℂ) (x : I → X) := ∏ i, q (x i)

theorem read_total (A : X →+ W) (x : I → X) :
    total I W (copies I A x) = A (total I X x) := (map_sum A x univ).symm

variable {I} [DecidableEq I]

def slot (i : I) (X : Type*) [AddCommGroup X] : X →+ I → X :=
  AddMonoidHom.mk' (fun x : X => (Pi.single i x : I → X)) (by
    intro x y
    funext j
    by_cases h : j = i <;> simp [h])

theorem total_slot (i : I) (z : X) : total I X (slot i X z) = z := by
  change (∑ j, (Pi.single i z : I → X) j) = z
  simp only [Pi.single_apply,sum_ite_eq',mem_univ,ite_true]

omit [Fintype I] in
theorem read_slot (i : I) (A : X →+ W) (z : X) :
    copies I A (slot i X z) = slot i W (A z) := by
  funext j
  change A ((Pi.single i z : I → X) j) = (Pi.single i (A z) : I → W) j
  by_cases h : j = i <;> simp [h]

variable (I) [Nonempty I] [Fintype X] (A B R S : X →+ W) (q : X → ℂ)

theorem summed_lower :
    complexBias A B R S q ≤
      complexBias (copies I A) (copies I B) (copies I R) (copies I S) (summed I q) := by
  have ht : Function.Surjective (total I X) := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact fun z => ⟨slot i X z,total_slot i z⟩
  apply complex_le
  intro a b r s ha hb hr hs
  refine le_trans ?_ (le_complex _ _ _ _ _ (ha.comp (total I W)) (hb.comp (total I W))
    (hr.comp (total I W)) (hs.comp (total I W)))
  unfold bias
  rw [← mean_onto (total I X) ht]
  simp only [summed,Function.comp_apply,read_total,le_refl]

variable {I} (i : I) (y : I → X)

def slice (L : X →+ W) (a : (I → W) → ℂ) (z : W) : ℂ :=
  a (copies I L y + slot i W (z - L (total I X y)))

omit [Nonempty I] [Fintype X] in
theorem bounded_slice (L : X →+ W) {a : (I → W) → ℂ} (ha : Bounded a) :
    Bounded (slice i y L a) := fun _ => ha _

omit [Nonempty I] [Fintype X] in
theorem slice_apply (L : X →+ W) (a : (I → W) → ℂ) (z : X) :
    slice i y L a (L (z + total I X y)) = a (copies I L (y + slot i X z)) := by
  rw [slice, map_add L, add_sub_cancel_right, map_add, read_slot]

omit [Nonempty I] in
theorem slice_estimate {a b r s : (I → W) → ℂ}
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    ‖𝔼 z, (fun x => a (copies I A x) * (summed I q x *
      (b (copies I B x) * (r (copies I R x) * s (copies I S x))))) (y + slot i X z)‖ ≤
      complexBias A B R S q := by
  refine le_trans ?_ (le_complex _ _ _ _ _ (bounded_slice i y A ha) (bounded_slice i y B hb)
    (bounded_slice i y R hr) (bounded_slice i y S hs))
  unfold bias
  rw [← mean_shift (fun z => slice i y A a (A z) * (q z * (slice i y B b (B z) *
    (slice i y R r (R z) * slice i y S s (S z))))) (total I X y)]
  simp only [slice_apply, summed, map_add (total I X), total_slot, add_comm (total I X y), le_refl]

variable (I)

theorem summed_exact :
    complexBias (copies I A) (copies I B) (copies I R) (copies I S) (summed I q) =
      complexBias A B R S q := by
  refine le_antisymm ?_ (summed_lower I A B R S q)
  obtain ⟨j⟩ := ‹Nonempty I›
  apply complex_le
  intro a b r s ha hb hr hs
  let f := fun x => a (copies I A x) * (summed I q x *
    (b (copies I B x) * (r (copies I R x) * s (copies I S x))))
  have hmean : (𝔼 x, f x) = 𝔼 x, 𝔼 z, f (x + slot j X z) := by
    rw [expect_comm]
    simp only [mean_shift, Fintype.expect_const]
  change ‖𝔼 x, f x‖ ≤ _
  rw [hmean]
  exact (norm_mean_le _).trans
    (expect_le univ_nonempty (fun x _ => slice_estimate A B R S q j x ha hb hr hs))

end FourLower
