import CutOverlaps.PacketGainRowTable
import CutOverlaps.PacketGainRowRoom

/-! Revealing the template and the coarse component of each target
bounds the uniform diameter of the full product. The target metric
already includes the common inner factor. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source
open Components

theorem replace_letters {k : ℕ} (x y : Path q.A) {d : ℝ}
    (close : ∀ i : Fin k, ∀ z ∈ Line.segment,
      dist (q.f (block 0 k x i) z) (q.f (block 0 k y i) z) ≤ d) :
    ∀ z ∈ Line.segment, dist (composeMaps q.f k x z) (composeMaps q.f k y z) ≤ k*d := by
  induction k with
  | zero => simp [composeMaps]
  | succ k ih =>
    intro z hz
    have slot : dist (q.f (x k) z) (q.f (y k) z) ≤ d := by
      simpa [block] using close ⟨k,Nat.lt_succ_self _⟩ z hz
    have rest := ih (fun i => close i.castSucc) _ (q.sys.forward (y k) hz)
    have one := (q.weak k x (q.sys.forward (x k) hz) (q.sys.forward (y k) hz)).trans slot
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*d)]
    exact (dist_triangle _ _ _).trans (add_le_add one rest)

variable {G X : Type*} [MetricSpace X] (g : q.A → G) (u : q.A → X)

def Sensitive : Prop :=
  ∀ a b, g a = g b → ∀ z ∈ Line.segment, dist (q.f a z) (q.f b z) ≤ dist (u a) (u b)

def coarseRow (k : ℕ) (R t : ℝ) :=
  readTable g u (k := k) (fun a => (a.1,Scale.part R t ∘ a.2))

theorem coarse_known (k : ℕ) (R t : ℝ) : (words q.A k).refines (q.coarseRow g u k R t) :=
  table_known g u _

theorem coarse_diameter [Fintype X] (tag : q.Sensitive g u)
    (k : ℕ) {R : ℝ} (pos : 0 < R) (card : (Fintype.card X:ℝ) ≤ R) (t : ℝ) :
    q.Uniform (q.coarseRow g u k R t) k (k * tolerance (Scale.resolution t)) := by
  intro x y same
  have eq : (g ∘ block 0 k y,Scale.part R t ∘ u ∘ block 0 k y) =
      (g ∘ block 0 k x,Scale.part R t ∘ u ∘ block 0 k x) := same
  obtain ⟨guards,targets⟩ := Prod.mk.inj eq.symm
  refine q.replace_letters x y (fun i z hz => ?_)
  exact (tag _ _ (congrFun guards i) z hz).trans
    (Scale.part_diameter pos card (congrFun targets i))

end Source
end DistinctPressure.PacketGain
