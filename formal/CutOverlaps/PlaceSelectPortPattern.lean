import CutOverlaps.PlaceSelectPortClass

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

structure Pattern (A : Type*) (s : ℕ) (X Y Z O C U : Type) where
  showPart : Y → C
  mid : Y → Z
  idx : Z → U
  read : ∀ e f, showPart e = showPart f → mid e = mid f → e = f
  reveal : ∀ e f, showPart e = showPart f → idx (mid e) = idx (mid f)
  pre : C → List A
  link : C → List A
  j₁ : C → Fin s
  j₂ : C → Fin s
  j₃ : C → Fin s
  W : X → List A
  M : Z → List A
  V : O → List A

namespace Pattern

variable (g : Pattern A s X Y Z O C U)
    {x : q.R → X} {e : q.R → Y} {v : q.R → O}
    {f : X → R} {h : O → L}

def render (a : List A) (B : Fin s → List A) (u : X) (y : Y) (o : O) :=
  let c := g.showPart y
  g.pre c ++ (a ++ (B (g.j₁ c) ++ (g.W u ++ (a ++
    (g.link c ++ (a ++ (B (g.j₂ c) ++ (g.M (g.mid y) ++ (a ++
      (a ++ (B (g.j₃ c) ++ (g.V o ++ a))))))))))))

structure Acts (q : Pack A) (a : List A) (B : Fin s → List A)
    (x : q.R → X) (e : q.R → Y) (v : q.R → O) : Prop where
  spell : ∀ u, q.word u = g.render a B (x u) (e u) (v u)
  first : Route.Uniform q.ν (g.j₁ ∘ g.showPart ∘ e) (fun u => ((),x u))
  second : Route.Uniform q.ν (g.j₂ ∘ g.showPart ∘ e)
    (fun u => (g.idx (g.mid (e u)),g.mid (e u)))
  last : Route.Uniform q.ν (g.j₃ ∘ g.showPart ∘ e) (fun u => ((),v u))
  fresh : Cells.Separate q.ν (label x) ((label e).pair (label v))
  free : Cells.Separate q.ν (label v) (label e)

variable {g}
local notation "p" => g.showPart ∘ e
local notation "z" => g.mid ∘ e
local notation "ℱ" => label (f ∘ x)
local notation "ℰ" => label e
local notation "𝒪" => label (h ∘ v)
local notation "δ" => label (p)

theorem Acts.front (t : g.Acts q a B x e v) (len : ∀ u, (g.W u ++ a).length ≤ b*n)
    (same : Disks.Stable φ I a g.W f (E*n)) :
    Test (φ := φ) (I := I) q a B n b E (g.j₁ ∘ p) (fun _ => ()) x
      (fun _ => g.W) (fun _ => f) ℱ ((ℰ).pair (label v)) := by
  refine ⟨t.first,?_,fun _ _ _ e => e.symm,fun _ => len,fun _ => same,?_⟩
  · intro u w eq
    exact ⟨congrArg (g.j₁ ∘ g.showPart) (show e w = e u from eq.1),rfl⟩
  intro u w eq
  have ext : e w = e u := eq.1
  have tail : v w = v u := eq.2
  let c := g.showPart (e u)
  refine ⟨g.pre c,g.pre c,g.link c ++ (a ++ (B (g.j₂ c) ++
    (g.M (g.mid (e u)) ++ (a ++ (a ++ (B (g.j₃ c) ++ (g.V (v u) ++ a))))))),?_,?_⟩
  · rw [t.spell,ext,tail]
    simp only [c,render,Disks.encoded,Function.comp_apply,List.append_assoc]
  rw [t.spell]
  simp only [c,render,Disks.encoded,Function.comp_apply,List.append_assoc]

end Pattern
end Port

end CutOverlaps.History.Sets
