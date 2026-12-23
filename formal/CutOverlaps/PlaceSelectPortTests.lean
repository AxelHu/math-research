import CutOverlaps.PlaceSelectPortPattern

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

theorem Acts.middle [Nonempty Z] (t : g.Acts q a B x e v)
    (len : ∀ u, (g.M u ++ a).length ≤ b*n) (same : ClassStable φ I a g.M g.idx (E*n)) :
    Test (φ := φ) (I := I) q a B n b E (g.j₂ ∘ p) (g.idx ∘ z) (z)
      (fun u => g.M ∘ Cylinder.clip g.idx u) (Cylinder.clip g.idx) ℰ ((δ).pair (label v)) := by
  refine ⟨t.second,?_,?_,fun _ _ => len _,same.clip,?_⟩
  · intro u w eq
    have aux : g.showPart (e w) = g.showPart (e u) := eq.1
    exact ⟨congrArg g.j₂ aux,g.reveal _ _ aux⟩
  · intro u w eq h
    have aux : g.showPart (e w) = g.showPart (e u) := eq.1
    change Cylinder.clip g.idx (g.idx (g.mid (e u))) (g.mid (e u)) =
      Cylinder.clip g.idx (g.idx (g.mid (e u))) (g.mid (e w)) at h
    rw [Cylinder.clips (g.reveal _ _ aux),Cylinder.clips rfl] at h
    exact g.read _ _ aux h.symm
  intro u w eq
  have aux : g.showPart (e w) = g.showPart (e u) := eq.1
  have tail : v w = v u := eq.2
  let c := g.showPart (e u)
  let left := fun r => g.pre c ++ (a ++ (B (g.j₁ c) ++ (g.W (x r) ++ (a ++ g.link c))))
  refine ⟨left w,left u,a ++ (B (g.j₃ c) ++ (g.V (v u) ++ a)),?_,?_⟩
  · rw [t.spell,tail]
    simp only [c,left,render,Disks.encoded,Function.comp_apply,List.append_assoc,aux,
      Cylinder.clips (g.reveal _ _ aux)]
  rw [t.spell]
  simp only [c,left,render,Disks.encoded,Function.comp_apply,List.append_assoc,Cylinder.clips rfl]

theorem Acts.back (t : g.Acts q a B x e v) (len : ∀ u, (g.V u ++ a).length ≤ b*n)
    (same : Disks.Stable φ I a g.V h (E*n)) :
    Test (φ := φ) (I := I) q a B n b E (g.j₃ ∘ p) (fun _ => ()) v
      (fun _ => g.V) (fun _ => h) 𝒪 δ := by
  refine ⟨t.last,?_,fun _ _ _ e => e.symm,fun _ => len,fun _ => same,?_⟩
  · intro u w eq
    exact ⟨congrArg g.j₃ (show g.showPart (e w) = g.showPart (e u) from eq),rfl⟩
  intro u w eq
  have aux : g.showPart (e w) = g.showPart (e u) := eq
  let c := g.showPart (e u)
  let left := fun r => g.pre c ++ (a ++ (B (g.j₁ c) ++ (g.W (x r) ++ (a ++
    (g.link c ++ (a ++ (B (g.j₂ c) ++ (g.M (g.mid (e r)) ++ a))))))))
  refine ⟨left w,left u,[],?_,?_⟩
  · rw [t.spell]
    simp only [c,left,render,Disks.encoded,Function.comp_apply,List.append_assoc,
      List.append_nil,aux]
  rw [t.spell]
  simp only [c,left,render,Disks.encoded,Function.comp_apply,List.append_assoc,List.append_nil]

end Pattern
end Port

end CutOverlaps.History.Sets
