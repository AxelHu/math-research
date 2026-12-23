import CutOverlaps.HistoryStagePrice

/-! A segment may depend on any revealed public parameter. In
particular the middle label need be separated only inside one
class of the public data. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

variable {r : Original G q} {j : q.A → Fin s} {y : q.A → T} {x : q.A → X}
    {W : T → X → Piece G} {R : T → X → J} {D Y : Cells q.A}

def Shown (r : Original G q) (a : Piece G) (B : Fin s → Piece G)
    (j : q.A → Fin s) (y : q.A → T) (x : q.A → X) (W : T → X → Piece G)
    (D : Cells q.A) : Prop :=
  ∀ u v, v ∈ D.atPoint u → ∃ A A' S : Piece G,
    Split (r.piece v) A (strip a (B (j u)) (W (y u) (x v))) S ∧
    Split (r.piece u) A' (strip a (B (j u)) (W (y u) (x u))) S

structure Test (r : Original G q) (a : Piece G) (B : Fin s → Piece G) (m b E : ℕ)
    (j : q.A → Fin s) (y : q.A → T) (x : q.A → X)
    (W : T → X → Piece G) (R : T → X → J) (Y D : Cells q.A) : Prop where
  fair : Route.Uniform q.ν j (fun u => (y u,x u))
  known : ∀ u v, v ∈ D.atPoint u → j v = j u ∧ y v = y u
  read : ∀ u v, v ∈ D.atPoint u → R (y u) (x u) = R (y u) (x v) → v ∈ Y.atPoint u
  len : ∀ t z, ((W t z).join a).length ≤ b*m
  same : ∀ t, stable a (W t) (R t) (E*m)
  visible : Shown r a B j y x W D

theorem Test.run [Finite X] (t : Test r a B m b E j y x W R Y D)
    (o : Window a B m b E H F)
    (pos : 0 < s) (short : ∀ u, (r.piece u).length ≤ H*m)
    (P : Word q.A l → V) (report : Clock.report q P (F*l*m)) (i : Fin l) :
    Route.stage q i P Y D (Dictionary.price q.ν x / s + feeStamp m) := by
  let tag := fun u => o.tag (j u) (W (y u) (x u))
  let e := fun t k z z' => o.edge k (W t z) (W t z')
  have recovered := Route.recovered q i P Y D j y x tag e R pos t.fair t.known
    (fun _ _ _ _ => o.loop _ _) (fun a => o.decoder _ _ (t.len a) (t.same a))
    t.read
  refine (recovered ?_).trans (add_le_add le_rfl (stamp_cost q tag))
  intro w v inD eq tail stamp
  obtain ⟨A,A',S,left,right⟩ := t.visible (w i) (v i) inD
  obtain ⟨hj,hy⟩ := t.known (w i) (v i) inD
  unfold tag at stamp
  rw [hj,hy] at stamp
  exact o.across r short P report i eq tail _ left right (t.len _ _) (t.len _ _) stamp

end CutOverlaps.History.Cylinder
