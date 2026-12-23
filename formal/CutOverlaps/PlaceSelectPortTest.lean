import CutOverlaps.PlaceSelectPortRow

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

variable {j : q.R → Fin s} {y : q.R → Z} {x : q.R → X}
    {W : Z → X → List A} {R : Z → X → J} {D ℒ : Cells q.R}

def Shown (q : Pack A) (a : List A) (B : Fin s → List A)
    (j : q.R → Fin s) (y : q.R → Z) (x : q.R → X) (W : Z → X → List A)
    (D : Cells q.R) : Prop :=
  ∀ u v, v ∈ D.atPoint u → ∃ L L' S : List A,
    q.word v = Disks.encoded L a (B (j u)) (W (y u) (x v)) S ∧
    q.word u = Disks.encoded L' a (B (j u)) (W (y u) (x u)) S

structure Test {φ : A → ℂ → ℂ} {I : Set ℂ} (q : Pack A) (a : List A) (B : Fin s → List A) (m b E : ℕ)
    (j : q.R → Fin s) (y : q.R → Z) (x : q.R → X)
    (W : Z → X → List A) (R : Z → X → J) (ℒ D : Cells q.R) : Prop where
  fair : Route.Uniform q.ν j (fun u => (y u,x u))
  known : ∀ u v, v ∈ D.atPoint u → j v = j u ∧ y v = y u
  read : ∀ u v, v ∈ D.atPoint u → R (y u) (x u) = R (y u) (x v) → v ∈ ℒ.atPoint u
  len : ∀ t z, (W t z ++ a).length ≤ b*m
  same : ∀ t, Disks.Stable φ I a (W t) (R t) (E*m)
  visible : Shown q a B j y x W D

theorem Test.run [Finite X] (t : Test (φ := φ) (I := I) q a B m b E j y x W R ℒ D)
    (o : Disks.Window φ I a B m b E H T)
    (pos : 0 < s) (short : ∀ u, (q.word u).length ≤ H*m)
    (P : Word q.R l → Y) (report : Scan.Report q φ I P (T*l*m)) (i : Fin l) :
    Route.stage (Scan.records q) i P ℒ D (Dictionary.price q.ν x / s + Disks.feeStamp m) := by
  let tag := fun u => o.tag (j u) (W (y u) (x u))
  let e := fun t k z z' => o.edge k (W t z) (W t z')
  have recovered := Route.recovered (Scan.records q) i P ℒ D j y x tag e R pos t.fair t.known
    (fun _ _ _ _ => o.loop _ _) (fun a => o.decoder _ _ (t.len a) (t.same a))
    t.read
  refine (recovered ?_).trans (add_le_add le_rfl (Disks.stamp_cost q.ν tag))
  intro w v inD eq tail stamp
  obtain ⟨A,A',S,left,right⟩ := t.visible (w i) (v i) inD
  obtain ⟨hj,hy⟩ := t.known (w i) (v i) inD
  unfold tag at stamp
  rw [hj,hy] at stamp
  exact across o short P report i eq tail _ left right (t.len _ _) (t.len _ _) stamp

end Port

end CutOverlaps.History.Sets
