import CutOverlaps.HistoryStageSplit

/-! Each tested segment may have any outer prefix. The data being
conditioned on must determine a common suffix for that segment. -/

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

def strip (a B W : Piece G) := ((a.join B).join W).join a

theorem Split.inside {U A W S A' V S' : Piece G} (p : Split U A W S)
    (q : Split W A' V S') : Split U (A.join A') V (S'.join S) := by
  refine ⟨?_,?_⟩
  · change U.length = A.length + A'.length + V.length + (S'.length + S.length)
    rw [p.1,q.1]
    omega
  intro z
  rw [p.2,q.2]
  rfl

theorem Split.to_encoded {U A B W S : Piece G} (p : Split U A (strip a B W) S) :
    ((encoded A a B W).join S).length = U.length ∧
    ∀ z, ((encoded A a B W).join S).act z = U.act z := by
  refine ⟨?_,fun z => (p.2 z).symm⟩
  rw [p.1]
  change A.length + a.length + B.length + W.length + a.length + S.length =
    A.length + (a.length + B.length + W.length + a.length) + S.length
  omega

theorem Window.across (o : Window a B m b E H F)
    (r : Original G q) (short : ∀ u, (r.piece u).length ≤ H*m)
    (P : Word q.A l → V) (report : Clock.report q P (F*l*m))
    (i : Fin l) {w v : Word q.A l} (label : P v = P w) (tail : Clock.tail i v = Clock.tail i w)
    (j : Fin s) {A A' S U W : Piece G}
    (first : Split (r.piece (v i)) A (strip a (B j) U) S)
    (second : Split (r.piece (w i)) A' (strip a (B j) W) S)
    (len : (U.join a).length ≤ b*m) (len' : (W.join a).length ≤ b*m)
    (same : o.tag j U = o.tag j W) : o.edge j.val U W := by
  obtain ⟨R,L,Z,rv,lv⟩ := split r i w v tail
  obtain ⟨_,left⟩ := (lv.inside first).to_encoded
  obtain ⟨eq,right⟩ := (rv.inside second).to_encoded
  have pos : 0 < l := Nat.zero_lt_of_lt i.isLt
  apply o.recover (l*m) (Nat.le_mul_of_pos_left m pos) j (L.join A) (R.join A')
    U W (S.join Z) len len' _ _ same
  · rw [eq,Nat.mul_left_comm H l]
    exact r.row_length short w
  intro t ht
  have h := report v w label t ht
  change dist (TestGeometry.product q.f v (⟨t,ht⟩ : unitInterval))
    (TestGeometry.product q.f w (⟨t,ht⟩ : unitInterval)) ≤ _ at h
  rw [r.row_action,r.row_action,Real.dist_eq,Nat.mul_assoc F l m] at h
  rw [line_apply _ ht,line_apply _ ht,left,right]
  exact h

end CutOverlaps.History.Cylinder
