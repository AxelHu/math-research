import CutOverlaps.PlaceSelectSplitDraw

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

namespace Sep
variable (p : Sep d a)

/-- Stop at the infimum of the true bit loss on I. Superadditivity
gives at most n draws before reaching n bits. -/
def walk (n : ℕ) (U : List A) : ℕ → Draw A
  | 0 => Draw.unit A
  | k+1 => if n ≤ loss φ I U then Draw.unit A else
      p.toDraw.chain (fun i => walk n (U ++ p.word i) k)

def stop (n : ℕ) := p.walk n [] n

def extra := Finset.univ.sup' Finset.univ_nonempty (fun i => charge d (p.word i))

theorem paid (i : p.X) : charge d (p.word i) ≤ p.extra :=
  Finset.le_sup' (f := fun i => charge d (p.word i)) (Finset.mem_univ i)

def restart (n : ℕ) : ℕ → Draw A
  | 0 => Draw.unit A
  | k+1 => (p.stop n).append (restart n k)

end Sep
end Split

end CutOverlaps.History.Sets
