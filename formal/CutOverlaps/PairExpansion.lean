import CutOverlaps.PairCocycle

/-! The exact signal consists of a fixed analytic term and two
evaluations of a uniformly controlled residue. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Swap
open TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {b m : ℕ}
    {i : A} {c x : ℝ} (s : Interval f) (q : Linearizer (f i) c)

def side (i j : A) (t : Word A b) (n : ℕ) (bit : Bool) :=
  swapWord (fun _ : Fin n => i) i j t bit

include s in
theorem side_twist (hc : c ∈ segment) (j : A) (t : Word A b)
    (n : ℕ) (hx : x ∈ segment) :
    twist q.h (product f (side i j t n false)) x -
      twist q.h (product f (side i j t n true)) x =
      delta (twist q.h (f j)) (f i) (product f t x) := by
  have hn := regular s (fun _ : Fin n => i)
  rw [product_repeat] at hn
  have hi := s.forward i
  have hj := s.forward j
  have ht := forward s t
  have ht' := regular s t
  have ri := letter s i
  have rj := letter s j
  have left := cocycle (coordinate q) hn
    (ri.compose (rj.compose ht' ht) (hj.comp ht))
    (hi.iterate n) hx ((hi.comp (hj.comp ht)) hx)
  have right := cocycle (coordinate q) hn
    (rj.compose (ri.compose ht' ht) (hi.comp ht))
    (hi.iterate n) hx ((hj.comp (hi.comp ht)) hx)
  rw [power q ri hi hc n ((hi.comp (hj.comp ht)) hx)] at left
  rw [power q ri hi hc n ((hj.comp (hi.comp ht)) hx)] at right
  unfold side
  rw [product_false,product_true,product_repeat,left,right,add_sub_add_left_eq_sub]
  exact exchanged q ri rj ht' hi hj ht hc hx

def remainder (h : ℝ → ℝ) (f : A → ℝ → ℝ) (i j : A)
    (t : Word A b) (n : ℕ) (w : Word A m) (x : ℝ) :=
  residue h (product f w) (product f (side i j t n false) x) -
  residue h (product f w) (product f (side i j t n true) x)

include s in
theorem expansion (hc : c ∈ segment) (j : A) (t : Word A b)
    (n : ℕ) (w : Word A m) (hx : x ∈ segment) :
    swapSignal f (fun _ : Fin n => i) i j t w x =
      delta (twist q.h (f j)) (f i) (product f t x) + remainder q.h f i j t n w x := by
  change reading (product f w ∘ product f (side i j t n false)) x -
    reading (product f w ∘ product f (side i j t n true)) x = _
  have a (bit : Bool) := split (coordinate q) (regular s w)
    (regular s (side i j t n bit)) hx (forward s _ hx)
  rw [a false,a true,←side_twist s q hc j t n hx,remainder]
  ring

end CutOverlaps.Line.Swap
