import CutOverlaps.HistoryStageSeparated

/-! The middle records may have overlapping images in different
public classes. Only records with the same public data are compared. -/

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

variable {Z : Type}

def ClassStable (a : Piece G) (M : Z → Piece G) (p : Z → X) (N : ℕ) : Prop :=
  ∀ z z', p z = p z' → (∀ t,
    dist (((M z).join a).act t) (((M z').join a).act t) ≤ period N) → z = z'

def DisjointClass (M : Z → Piece G) (p : Z → X) : Prop :=
  ∀ z z', p z = p z' → ∀ t t', (M z).act t = (M z').act t' → z = z'

variable {M : Z → Piece G} {p : Z → X}

theorem class_distance (dis : DisjointClass (G := G) (Z := Z) (X := X) M p)
    (a : Piece G) {N : ℕ}
    (span : ∀ z, 2 * period N ≤ |Scaled.gap (line ((M z).join a))|) :
    ClassStable a M p N := by
  intro z z' eq near
  obtain ⟨u,v,len,inside⟩ := width (continuous _) (span z)
  have pos := period_pos N
  obtain ⟨t,ht,mid⟩ := inside (show (u+v)/2 ∈ Icc u v from
    ⟨by linarith only [len,pos],by linarith only [len,pos]⟩)
  let y : unitInterval := ⟨t,ht⟩
  rw [line_apply _ ht] at mid
  have bound := near y
  rw [Subtype.dist_eq,Real.dist_eq] at bound
  change ((M z).act (a.act y) : ℝ) = _ at mid
  change |((M z).act (a.act y) : ℝ) - ((M z').act (a.act y) : ℝ)| ≤ _ at bound
  rw [mid] at bound
  obtain ⟨left,right⟩ := abs_le.mp bound
  have within : ((M z').act (a.act y) : ℝ) ∈ Icc u v :=
    ⟨by linarith only [len,right],by linarith only [len,left]⟩
  obtain ⟨w,hw,hw'⟩ := inside within
  rw [line_apply _ hw] at hw'
  exact dis z z' eq (a.act ⟨w,hw⟩) (a.act y) (Subtype.ext hw')

theorem disjoint_scale (G : Generators σ) (b : ℕ) :
    ∃ D : ℕ, ∀ E ≥ D, ∀ᶠ m in atTop,
      ∀ {Z X : Type} (a : Piece G) (M : Z → Piece G) (p : Z → X),
        (∀ z, ((M z).join a).length ≤ b*m) → DisjointClass M p →
        ClassStable a M p (E*m) := by
  obtain ⟨D,wide⟩ := length_gap G b
  refine ⟨D+1,?_⟩
  intro E high
  filter_upwards [Jet.absorb (show D < E from high) 2] with m reach
  intro Z X a M p short separate
  exact class_distance separate a fun z => reach.trans (wide m _ (short z))

end CutOverlaps.History.Cylinder
