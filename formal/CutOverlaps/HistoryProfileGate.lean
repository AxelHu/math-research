import CutOverlaps.HistoryProfileRestart
import CutOverlaps.HistoryGateActual

/-! The starting levels lost in each finite gate are charged at
its true concatenation points. They do not depend on the scale n. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open Gate
variable {i b₀ : ℕ} (r : Draw G) (bridge : Bool × Fin M → Piece G)

def fee (D : Distortion.Data G.map Line.segment) := ⌈toll D⌉₊

theorem empty_charge (D : Distortion.Data G.map Line.segment) :
    Tail.charge D (Piece.empty G) ≤ fee D := by
  rw [Tail.charge,empty_cost,zero_add]
  exact Nat.le_ceil _

theorem block (pos : 0 ≤ δ) (h : Good D J δ n c i r.ν r.piece)
    (size : ∀ s, Tail.charge D (bridge s) ≤ b₀) (s : Bool × Fin M) :
    Good D J δ (3*n) (3*c+b₀+fee D) (3*i+2*c+b₀)
      ((r.ν.prod r.ν).prod r.ν) (fun z => Gate.triple r bridge s z.1 z.2) := by
  have w := (h.concat pos h).surround pos (bridge s) (Piece.empty G) (size s)
    (empty_charge D)
  have g := h.concat pos w
  rw [show n+(n+n)=3*n by omega,show c+(b₀+(c+c)+fee D)=3*c+b₀+fee D by omega,
    show i+c+(b₀+(i+c+i))=3*i+2*c+b₀ by omega] at g
  refine g.reindex (rotate r) ?_ ?_
  · rintro ⟨⟨x,y⟩,u⟩
    simp only [rotate,Equiv.coe_fn_mk,prod_weight]
    ring
  rintro ⟨⟨x,y⟩,u⟩
  simp only [rotate,Equiv.coe_fn_mk,Gate.triple,Piece.empty_right]

theorem fixed_gate (pos : 0 ≤ δ) (h : Good D J δ n c i r.ν r.piece)
    (size : ∀ s, Tail.charge D (bridge s) ≤ b₀) (l : ℕ) (s : Index l M) :
    Good D J δ (l*(3*n)) (l*(3*c+b₀+fee D)+fee D)
      (l*((3*i+2*c+b₀)+(3*c+b₀+fee D)))
      ((endsLaw r l).prod (middleLaw r l)) (fun z => Gate.word r bridge l (s,z)) := by
  induction l with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact Good.aux (fun _ => empty_charge D)
  | succ l ih =>
    have g := (block r bridge pos h size (s 0)).concat pos (ih (Fin.tail s))
    simp only [Nat.succ_mul l]
    rw [Nat.add_comm (l*(3*n)),
      Nat.add_comm (l*(3*c+b₀+fee D)),Nat.add_assoc (3*c+b₀+fee D),
      Nat.add_comm (l*((3*i+2*c+b₀)+(3*c+b₀+fee D)))]
    exact g.reindex (peel r l) (peel_weight r l) (fun _ => rfl)

theorem gate [NeZero M] (pos : 0 ≤ δ) (h : Good D J δ n c i r.ν r.piece)
    (size : ∀ s, Tail.charge D (bridge s) ≤ b₀) (l : ℕ) :
    Good D J δ (l*(3*n)) (l*(3*c+b₀+fee D)+fee D)
      (l*((3*i+2*c+b₀)+(3*c+b₀+fee D)))
      (Gate.law r l M) (Gate.word r bridge l) :=
  Good.mix (fixed_gate r bridge pos h size l)

end CutOverlaps.History.Profile
