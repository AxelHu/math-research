import CutOverlaps.HistoryMacroMany
import CutOverlaps.HistoryMacroCut

/-! One summand uses p complete packets before the cut packet,
p more after it, and a final independent p packets. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

def width (p : ℕ) := p+(1+(p+p))

namespace Cut
variable {r : Original G q} {L : Bool → Piece G} {T : Fin J → Piece G}
    (s : Cut r L T) (p : ℕ)

abbrev Env (p : ℕ) := Gate.MultiEnv (s.Outer p) (Word q.A p) J
abbrev envLaw (p : ℕ) := ((s.outerLaw p).prod (Clock.row q p)).prod (Cylinder.coin J)

def align : (s.Env p × Bool) × s.Inner p ≃
    Word q.A p × q.A × Word q.A p × Word q.A p where
  toFun u := (u.1.1.1.1.1,s.put ((u.1.1.1.1.2,u.1.2,u.1.1.2),u.2.1),u.2.2,u.1.1.1.2)
  invFun v :=
    let e := s.put.symm v.2.1
    (((((v.1,e.1.1),v.2.2.2),e.1.2.2),e.1.2.1),e.2,v.2.2.1)
  left_inv u := by simp only [Equiv.symm_apply_apply]
  right_inv v := by
    change (v.1,s.put (s.put.symm v.2.1),v.2.2) = v
    rw [Equiv.apply_symm_apply]

theorem align_mass (u : (s.Env p × Bool) × s.Inner p) :
    (((s.envLaw p).prod GroupGain.coin).prod (s.innerLaw p)).real {u} =
    ((Clock.row q p).prod (q.ν.prod ((Clock.row q p).prod
      (Clock.row q p)))).real {s.align p u} := by
  obtain ⟨⟨⟨⟨⟨a,x⟩,w⟩,j⟩,i⟩,z,v⟩ := u
  simp only [align,Equiv.coe_fn_mk,envLaw,outerLaw,innerLaw,prod_weight,s.weight,selector]
  ring

theorem align_word (u : (s.Env p × Bool) × s.Inner p) :
    Gate.summand (s.outer p) (fun w : Word q.A p => r.row w) (s.inner p) L T u.1 u.2 =
      (r.row (s.align p u).1).join ((r.piece (s.align p u).2.1).join
        ((r.row (s.align p u).2.2.1).join (r.row (s.align p u).2.2.2))) := by
  obtain ⟨⟨⟨⟨⟨a,x⟩,w⟩,j⟩,i⟩,z,v⟩ := u
  simp only [align,Equiv.coe_fn_mk,Gate.summand,s.shape,Gate.link,outer,inner,Piece.join_assoc]

def one : Packing r (width p)
    (((s.envLaw p).prod GroupGain.coin).prod (s.innerLaw p))
    (fun u => Gate.summand (s.outer p) (fun w : Word q.A p => r.row w) (s.inner p)
      L T u.1 u.2) :=
  ((Packing.row r p).join ((Packing.packet r).join
    ((Packing.row r p).join (Packing.row r p)))).reindex (s.align p) (s.align_mass p) (s.align_word p)

def all [NeZero J] (M : ℕ) : Packing r (M*width p)
    (GroupGain.draw (s.envLaw p) (s.innerLaw p) M)
    (Gate.composite (s.outer p) (fun w : Word q.A p => r.row w) (s.inner p) L T M) := by
  letI := ThreeSegment.row_prob q p
  exact (s.one p).many M

end Cut
end CutOverlaps.History.Macro
