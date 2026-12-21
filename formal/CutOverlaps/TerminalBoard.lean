import CutOverlaps.TerminalData

noncomputable section

/-! The true posterior satisfies the geometric
hypotheses of the deterministic pair estimate.
The scale information and terminal label come from
the data, while the means use the product reference. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.View
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ}
    {w : Frames E L K m} (v : View w) (p : Fin m → Law E)
    (η : ℝ) (n : ℕ) (P : Measure (Samples p)) [IsProbabilityMeasure P]

theorem common_cell (i : Fin m) (x y : Samples p)
    (hy : y ∈ (w.data p η n i).atPoint x) :
    (Reference.grid (fun _ : K => (0:Fin 3))).cell (w.start (w.marks p x) i)
      (v.act (w.marks p x) i (v.value p i y)) = w.terminal p i x := by
  rw [v.absolute p i x y]
  have h := w.terminal_eq p η n i hy
  simpa only [Frames.terminal,Frames.field,w.marks_eq p η n i hy] using h

theorem single_recovery (i : Fin m) (ready : w.ready p i) (x y : Samples p)
    (hy : y ∈ (w.data p η n i).atPoint x) (θ : K → Fin 3) :
    (Reference.reader (p i) (w.mark i) (w.field p x i) (w.marks p x i)).value θ
      (w.stop (w.marks p x)) (v.act (w.marks p x) i (v.value p i y)) =
        v.act (w.marks p x) i (v.value p i y) := by
  rw [v.absolute p i x y]
  have eq := congrFun (w.marks_eq p η n i hy) i
  rw [←eq]
  exact Reference.recover (p i) (w.mark i) _ (ready x) (y i) θ

theorem separation (i : Fin m) (ready : w.ready p i) (x y z : Samples p)
    (hy : y ∈ (w.data p η n i).atPoint x) (hz : z ∈ (w.data p η n i).atPoint x) :
    let A := v.act (w.marks p x) i
    let Y := A (v.value p i y)
    let Z := A (v.value p i z)
    Y = Z ∨ 1/4 < (2:ℝ)^w.stop (w.marks p x) * dist Y Z := by
  dsimp only
  rw [v.absolute p i x y,v.absolute p i x z]
  have eq := congrFun ((w.marks_eq p η n i hy).trans (w.marks_eq p η n i hz).symm) i
  exact (ready x (y i) (z i) eq).imp_right fun h => (le_max_right _ _).trans_lt h

def board (i : Fin m) (ready : w.ready p i) (x : Samples p)
    (live : 0 < P.real ((w.data p η n i).atPoint x)) : Board (v.draw p η n P i x) where
  L := v.index p i x
  b := w.start (w.marks p x) i
  T := w.stop (w.marks p x)
  ρ := v.scale (w.marks p x) i
  between := v.between _ _
  image := v.act (w.marks p x) i
  similarity := v.similarity _ _
  coarse := ⟨fun _ => 0,fun j k =>
    (v.common_cell p η n i x _ (Kernel.supported P _ live j)).trans
      (v.common_cell p η n i x _ (Kernel.supported P _ live k)).symm⟩
  resolved j k := v.separation p η n i ready x _ _
    (Kernel.supported P _ live j) (Kernel.supported P _ live k)
  read := Reference.reader (p i) (w.mark i) (w.field p x i) (w.marks p x i)
  exact_value j := v.single_recovery p η n i ready x _ (Kernel.supported P _ live j)

end CutOverlaps.Dictionary.View

/-! Each sampled point receives exactly its original
individual bill. The expected value of the posterior
average is the expectation in the true joint law. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ}

def Frames.bill (w : Frames E L K m) (p : Fin m → Law E) (η : ℝ) (n l : ℕ)
    (i : Fin m) (x : Samples p) :=
  (2:ℝ)^(Transfer.width K+1)*extent K +
    32*((2:ℝ)^(Transfer.width K+1)*w.cheap p η n i x + (2:ℝ)⁻¹^l * w.total p i x)

namespace View

variable {w : Frames E L K m} (v : View w) (p : Fin m → Law E)
    (η : ℝ) (n : ℕ) (P : Measure (Samples p)) [IsProbabilityMeasure P]

theorem motion (i : Fin m) (ready : w.ready p i) (x : Samples p)
    (live : 0 < P.real ((w.data p η n i).atPoint x))
    (y : Samples p) (hy : y ∈ (w.data p η n i).atPoint x) :
    (v.board p η n P i ready x live).motion (v.value p i y) = w.all p i y := by
  funext k
  change (Reference.reader (p i) (w.mark i) (w.field p x i) (w.marks p x i)).motion
    (v.act (w.marks p x) i (v.value p i y)) k = _
  rw [v.absolute p i x y,←w.marks_eq p η n i hy]
  simp only [Frames.field,←w.marks_eq p η n i hy]
  exact Reference.account (p i) (w.mark i) (w.field p y i) (Rectangle.value p i y) k

theorem paid (l : ℕ) (i : Fin m) (ready : w.ready p i) (x : Samples p)
    (live : 0 < P.real ((w.data p η n i).atPoint x))
    (y : Samples p) (hy : y ∈ (w.data p η n i).atPoint x) :
    (v.board p η n P i ready x live).point (w.expensive p η n x) l (v.value p i y) =
      w.bill p η n l i y := by
  rw [Board.point,v.motion p η n P i ready x live y hy]
  simp only [Frames.bill,Frames.cheap,Frames.total,Frames.levels,w.expensive_eq p η n i hy,
    w.marks_eq p η n i hy]
  rfl

theorem sampled (l : ℕ) (i : Fin m) (ready : w.ready p i) (x : Samples p)
    (live : 0 < P.real ((w.data p η n i).atPoint x)) :
    v.tail p η n P l i x ≤
      Board.factor K * (Kernel.sample P ((w.data p η n i).atPoint x)).mean
        (w.bill p η n l i) := by
  let q := v.board p η n P i ready x live
  refine (q.posterior (w.expensive p η n x) l).trans_eq ?_
  rw [Board.bill,Law.mean]
  apply congrArg (Board.factor K * ·)
  refine sum_congr rfl fun j _ => ?_
  exact congrArg ((v.draw p η n P i x).weight j * ·)
    (v.paid p η n P l i ready x live _ (Kernel.supported P _ live j))

theorem expected (l : ℕ) (i : Fin m) (ready : w.ready p i) :
    (∫ x, v.tail p η n P l i x ∂P) ≤ Board.factor K * ∫ x, w.bill p η n l i x ∂P := by
  refine le_trans (integral_mono_ae Integrable.of_finite Integrable.of_finite
    (show ∀ᵐ x ∂P, v.tail p η n P l i x ≤
        Board.factor K * (Kernel.sample P ((w.data p η n i).atPoint x)).mean (w.bill p η n l i)
      from (Kernel.live _ _).mono (fun x hx => v.sampled p η n P l i ready x hx))) ?_
  rw [integral_const_mul,Kernel.expectation]

end View
end CutOverlaps.Dictionary
