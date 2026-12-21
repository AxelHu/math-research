import CutOverlaps.PrefixMarkers

noncomputable section

/-! At each position the exact affine product can be
decoded from the translation and the one local marker.
No conditioning on the other markers is used here. -/

open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Cells

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)
    (s : A → RatioMark K) (c : A → Space K)

def action (j : Fin m) (x : Samples (a.laws hp)) :=
  multiply (Affine.letter (RatioMark.linear s) c) (a.len j) (Rectangle.value (a.laws hp) j x)

theorem price_action (j : Fin m) :
    price (a.joint hp) (a.action hp s c j) =
      entropyOf p (productLabel (Affine.letter (RatioMark.linear s) c) (a.len j)) := by
  let f := Affine.letter (RatioMark.linear s) c
  refine Eq.trans ?_ (entropy_shift p (productLabel f (a.len j)) (a.pos j.val))
  apply price_read (a.source hp)
  intro x y
  rw [action,action,a.value,a.value,multiply_depends f _ (a.part_eq y j),
    multiply_depends f _ (a.part_eq x j)]
  exact (product_eq f _ _ _).symm

theorem recover (j : Fin m) :
    ((label ((a.view s c).value (a.laws hp) j)).pair
      (label (a.factor hp s c j))).refines (label (a.action hp s c j)) := by
  intro x y e
  let v := Rectangle.value (a.laws hp) j
  let f := RatioMark.linear s
  have pt : Affine.point f c (a.len j) (v y) = Affine.point f c (a.len j) (v x) := e.1
  have mk : multiply s (a.len j) (v y) = multiply s (a.len j) (v x) := e.2
  change multiply (Affine.letter f c) (a.len j) (v y) =
    multiply (Affine.letter f c) (a.len j) (v x)
  funext z
  rw [Affine.action,Affine.action,pt]
  have eq := congrArg RatioMark.act mk
  rw [RatioMark.act_word,RatioMark.act_word] at eq
  exact congrArg (fun g : AddMonoid.End (Space K) => Affine.point f c (a.len j) (v x) + g z) eq

theorem price_relative (j : Fin m) :
    entropyOf p (productLabel (Affine.letter (RatioMark.linear s) c) (a.len j)) -
      entropyOf p (productLabel s (a.len j)) ≤
      price (a.joint hp) ((a.view s c).value (a.laws hp) j) := by
  rw [←a.price_factor hp s c j,←a.price_action hp s c j,sub_le_iff_le_add]
  exact (Shared.monotone (a.joint hp) (a.recover hp s c j) (blank _)).trans
    (Shared.pair _ _ _ _)

end CutOverlaps.Dictionary.Layout

/-! The remaining scalar quantities are the number
of expensive absolute levels and the bill for the
single unshifted terminal cell at each test. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags

variable {A K Ω : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K] [Fintype Ω]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t N m : ℕ} {q : Schedule Ω N (t*b) m}

theorem Average.le {u : Ω → ℝ} {r : ℝ} (h : ∀ x, u x ≤ r) :
    Average.mean q u ≤ r := by
  refine le_trans ?_ (Average.constant q r).le
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q.nn x)

theorem Average.ge {u : Ω → ℝ} {r : ℝ} (h : ∀ x, r ≤ u x) :
    r ≤ Average.mean q u := by
  refine le_trans (Average.constant q r).ge ?_
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q.nn x)

namespace Series

variable (a : Series p f c τ b t q)

def translations := Average.mean q fun u =>
  ∑ i ∈ (a.trial u).tests, price (a.trial u).joint ((a.trial u).view.value (a.trial u).laws i)

def terminals := Average.mean q fun u =>
  ∑ i ∈ (a.trial u).tests, (a.trial u).frames.endCost (a.trial u).laws (a.trial u).joint i

theorem difference : a.margin = a.translations - a.terminals := by
  unfold margin translations terminals
  simp only [sum_sub_distrib,Average.sub]

theorem earned {r : ℝ}
    (h : ∀ u, ∀ i ∈ (a.trial u).tests,
      r*(t*b:ℕ) ≤ price (a.trial u).joint ((a.trial u).view.value (a.trial u).laws i)) :
    r*volume t b m ≤ a.translations := by
  apply Average.ge
  intro u
  refine le_trans ?_ (sum_le_sum (s := (a.trial u).tests) (h u))
  rw [sum_const,(a.trial u).size,q.size,nsmul_eq_mul,volume]
  exact le_of_eq (by ring)

end Series
end CutOverlaps.Dictionary
