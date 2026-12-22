import CutOverlaps.PairGeometry
import CutOverlaps.PairIncrements

/-! A single packet A Lᵢ B R. For the independent summand
we evaluate the derivative of the whole word A Lᵢ B at R(0).
The B term therefore cancels exactly in the coupled difference. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Packets
open TestGeometry GroupGain Swap

variable {A : Type*} [Nonempty A] {l b m n : ℕ}

def core (L : Bool → Word A l) (a : Mark A b) (v : Word A b) :
    Word A (b + (l + b)) :=
  Fin.append a.1.1 (Fin.append (L a.2) v)

def observation (f : A → ℝ → ℝ) (w : Word A m) := reading (product f w)

def term (f : A → ℝ → ℝ) (L : Bool → Word A l) (b : ℕ)
    (a : Word A b × Word A b) (i : Bool) (v : Word A b) :=
  observation f (core L (a,i) v) (product f a.2 0)

variable {f : A → ℝ → ℝ} (s : Interval f) (L : Bool → Word A l)
    {x : ℝ}

include s in
theorem append (u : Word A m) (v : Word A n) (hx : x ∈ segment) :
    observation f (Fin.append u v) x =
      observation f u (product f v x) + observation f v x := by
  unfold observation
  rw [product_append]
  exact (regular s u).add (regular s v) hx (forward s v hx)

include s in
theorem single_split (a : Mark A b) (v : Word A b) (hx : x ∈ segment) :
    observation f (single L a v) x =
      observation f (core L a v) (product f a.1.2 x) + observation f a.1.2 x := by
  have p : product f (single L a v) = product f (core L a v) ∘ product f a.1.2 := by
    change product f (Fin.append a.1.1 (Fin.append (L a.2) (Fin.append v a.1.2))) = _
    simp only [core,product_append,Function.comp_assoc]
  unfold observation
  rw [p]
  exact (regular s _).add (regular s _) hx (forward s _ hx)

include s in
theorem split_term (a : Word A b × Word A b) (i : Bool) (v : Word A b) :
    term f L b a i v =
      reading (product f a.1 ∘ product f (L i)) (product f v (product f a.2 0)) +
        observation f v (product f a.2 0) := by
  have p : product f (core L (a,i) v) = product f (Fin.append a.1 (L i)) ∘ product f v := by
    simp only [core,product_append,Function.comp_assoc]
  unfold term observation
  rw [p,(regular s _).add (regular s _) (forward s a.2 origin)
    (forward s v (forward s a.2 origin)),product_append]

include s in
theorem gap (q : SwapPair f) (a : Word A b × Word A b) (v : Word A b) :
    term f q.word b a false v - term f q.word b a true v =
      q.signal a.1 (product f v (product f a.2 0)) := by
  rw [split_term s,split_term s,add_sub_add_right_eq_sub]
  rfl

end CutOverlaps.Line.Packets
