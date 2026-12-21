import CutOverlaps.PacketRestriction

/-! Variance refinement at every fixed physical grid and the exact
zero contribution of coordinates not yet used. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {E L T K : Type*} [Fintype K] (p : Law E) (f : E → L) (i : Fin p.size)

theorem restrict_average {g : E → T} (h : related g f) {z : E} (hz : f z = f (p.value i))
    (Y : E → ℝ) :
    Cell.average (partLaw p f i) g Y z = Cell.average p g Y z := by
  rw [Cell.weights,Cell.weights]
  exact restrict_mean p f i h hz Y

theorem restrict_center {g : E → T} (h : related g f) {z : E} (hz : f z = f (p.value i))
    (Y : E → Space K) :
    Cell.center (partLaw p f i) g Y z = Cell.center p g Y z :=
  restrict_mean p f i h hz Y

theorem restrict_variance {g : E → T} (h : related g f) (Y : E → Space K)
    (a : Fin (partLaw p f i).size) (n : ℕ) :
    variance (partLaw p f i) g a Y n =
      variance p g ((rowLaw p f i).value a) Y n := by
  have hz := part_known p f i a
  rw [variance,variance,restrict_center p f i h hz,restrict_average p f i h hz]
  rfl

theorem nested (Y : E → Space K) (θ : K → Fin 3) {n t : ℕ} (h : t ≤ n) :
    related (Reference.label f Y (Reference.grid θ) n)
      (Reference.label f Y (Reference.grid θ) t) := by
  intro x y e
  have a := Prod.mk.inj e
  refine Prod.ext a.1 ?_
  have b := a.2
  clear a e
  induction n,h using Nat.le_induction with
  | base => exact b
  | succ n _ ih => exact ih ((Reference.grid θ).finer n _ _ b)

theorem zero_variance (a : Fin p.size) (n : ℕ) :
    variance p f a (fun _ => (0 : Space K)) n = 0 := by
  simp [variance,Cell.center,Cell.average]

end CutOverlaps.Dictionary.Packet
