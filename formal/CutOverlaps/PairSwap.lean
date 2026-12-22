import CutOverlaps.LineStatement
import CutOverlaps.RadialBands

/-! Two equal-length inner words with a uniform separation test
after every outer word. Only the middle letters are exchanged. -/

noncomputable section
open Set MobiusOverlaps.Cuts

namespace CutOverlaps.Line
open Angles TestGeometry

variable {A : Type*} {a b m : ℕ}

/-- The two singletons are sampled at separate cuts. The order
`false` uses i then j, and `true` uses j then i. -/
def swapWord (outer : Word A a) (i j : A) (inner : Word A b)
    (bit : Bool) : Word A (a + (1 + (1 + b))) :=
  Fin.append outer (Fin.append (fun _ : Fin 1 => if bit then j else i)
    (Fin.append (fun _ : Fin 1 => if bit then i else j) inner))

variable [Nonempty A] {f : A → ℝ → ℝ}

def swapSignal (f : A → ℝ → ℝ) (outer : Word A a) (i j : A)
    (inner : Word A b) (w : Word A m) (x : ℝ) : ℝ :=
  radial (deriv (product f w ∘ product f (swapWord outer i j inner false)) x) -
  radial (deriv (product f w ∘ product f (swapWord outer i j inner true)) x)

structure SwapPair (f : A → ℝ → ℝ) where
  a : ℕ
  b : ℕ
  outer : Word A a
  inner : Word A b
  i : A
  j : A
  ne : i ≠ j
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  estimate : ∀ {m : ℕ} (w : Word A m) {x y : ℝ}, x ∈ segment → y ∈ segment →
    let F := swapSignal f outer i j inner w
    lo * dist x y ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ hi * dist x y

namespace SwapPair

variable (q : SwapPair f)

def word := swapWord q.outer q.i q.j q.inner

def signal (w : Word A m) := swapSignal f q.outer q.i q.j q.inner w

theorem bound (w : Word A m) {x y : ℝ} (hx : x ∈ segment) (hy : y ∈ segment) :
    q.lo * dist x y ≤ dist (q.signal w x) (q.signal w y) ∧
    dist (q.signal w x) (q.signal w y) ≤ q.hi * dist x y :=
  q.estimate w hx hy

theorem signal_eq (w : Word A m) (x : ℝ) : q.signal w x =
    radial (deriv (product f w ∘ product f (q.word false)) x) -
    radial (deriv (product f w ∘ product f (q.word true)) x) := rfl

end SwapPair
end CutOverlaps.Line
