import CutOverlaps.PlaceSelectPortTests

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Cells Dictionary DistinctPressure.PacketGain
variable {q : Pack A} {s b E H T N : ℕ} {B : Fin s → List A} {a : List A}
    {X Y J Z : Type}
local notation "run" => RealMultipliers.word φ
variable {O C U R L : Type}
namespace Pattern

variable {g : Pattern A s X Y Z O C U}
    {x : q.R → X} {e : q.R → Y} {v : q.R → O}
    {f : X → R} {h : O → L}
local notation "p" => g.showPart ∘ e
local notation "z" => g.mid ∘ e
local notation "ℱ" => label (f ∘ x)
local notation "ℰ" => label e
local notation "𝒪" => label (h ∘ v)
local notation "δ" => label (p)

variable [Finite X] [Finite Z] [Nonempty Z] [Finite O]

theorem Acts.reverse (t : g.Acts q a B x e v)
    (o : Disks.Window φ I a B n b E H T) (pos : 0 < s)
    (short : ∀ u, (q.word u).length ≤ H*n)
    (first : ∀ u, (g.W u ++ a).length ≤ b*n)
    (second : ∀ u, (g.M u ++ a).length ≤ b*n)
    (last : ∀ u, (g.V u ++ a).length ≤ b*n)
    (hf : Disks.Stable φ I a g.W f (E*n))
    (hm : ClassStable φ I a g.M g.idx (E*n))
    (hh : Disks.Stable φ I a g.V h (E*n))
    {α : ℝ}
    (paid : Dictionary.price q.ν (p) +
      (Dictionary.price q.ν x / s + Disks.feeStamp n) +
      (Dictionary.price q.ν (z) / s + Disks.feeStamp n) +
      (Dictionary.price q.ν v / s + Disks.feeStamp n) ≤ α*n) (l : ℕ) :
    Scan.Reverse q φ I (tripleLabel (f ∘ x) e (h ∘ v)) l (T*l*n) (α*l*n) := by
  apply Scan.reverse_of_condition
  intro P report
  exact Cylinder.count_three (q := Scan.records q) x e v (f ∘ x) (h ∘ v) (p)
    (fun _ _ eq => congrArg g.showPart eq)
    (fun _ _ eq => congrArg f eq) (fun _ _ eq => congrArg h eq)
    t.fresh t.free paid P
    ((t.front first hf).run o pos short P report)
    ((t.middle second hm).run o pos short P report)
    ((t.back last hh).run o pos short P report)

end Pattern
end Port

end CutOverlaps.History.Sets
