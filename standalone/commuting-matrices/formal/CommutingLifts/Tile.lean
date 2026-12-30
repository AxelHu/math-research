module
public import CommutingLifts.Close

/-!
# Moves on labelled diagrams
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

open Sign Shape

/-- The six labels. The second row denotes the tangent vector. -/
inductive Edge
  | a | b | c
  | x | y | z
  deriving DecidableEq, Repr

def Edge.next : Edge → Edge
  | a => b
  | b => c
  | c => a
  | x => y
  | y => z
  | z => x

abbrev Labeling (I K : Type*) := Edge → Matrix I I K

def turn (M : Labeling I K) : Labeling I K := M ∘ Edge.next

omit [Field K] [Fintype I] [LinearOrder I] in
lemma turn_three (M : Labeling I K) : turn (turn (turn M)) = M := by
  funext e
  cases e <;> rfl

structure Tile where
  kind : Shape
  i : Edge
  j : Edge
  k : Edge
  l : Edge
  m : Edge
  n : Edge
  s : Sign
  t : Sign
  u : Sign
  deriving DecidableEq, Repr

inductive Move
  | rot
  | exch
  | cut
  | par
  | cyc
  deriving Repr

namespace Tile

def step (w : Tile) : Move → Tile
  | .rot =>
    match w.kind with
    | T => ⟨T,w.j,w.k,w.i,w.m,w.n,w.l,w.t,w.u,w.s⟩
    | H => ⟨H,w.j,w.k,w.l,w.m,w.n,w.i,w.t,w.u,w.s.flip⟩
  | .exch =>
    match w.kind with
    | T => ⟨T,w.l,w.m,w.n,w.i,w.j,w.k,w.s.flip,w.t.flip,w.u.flip⟩
    | H => w
  | .cut =>
    match w.s with
    | eq => {w with kind := match w.kind with | T => H | H => T}
    | _ => w
  | .par =>
    match w.kind, w.s, w.t with
    | T, eq, eq => {w with i := w.l, l := w.i}
    | _, _, _ => w
  | .cyc => ⟨w.kind,w.i.next,w.j.next,w.k.next,w.l.next,w.m.next,w.n.next,w.s,w.t,w.u⟩

def value (M : Labeling I K) (w : Tile) :=
  walk w.kind (M w.i) (M w.j) (M w.k) (M w.l) (M w.m) (M w.n) w.s w.t w.u

/-- Include the three cyclic relabellings, with multiplicities. -/
def orbit (M : Labeling I K) (w : Tile) :=
  value M w + value (turn M) w + value (turn (turn M)) w

lemma value_step (M : Labeling I K) (w : Tile) (op : Move) (h : op ≠ .cyc) :
    value M (w.step op) = value M w := by
  rcases w with ⟨d,i,j,k,l,m,n,s,t,u⟩
  cases op with
  | rot =>
    cases d
    · exact (walk_T ..).symm
    · exact (walk_H ..).symm
  | exch =>
    cases d
    · exact (walk_exchange ..).symm
    · rfl
  | cut =>
    cases s
    · rfl
    · cases d
      · exact walk_cut ..
      · exact (walk_cut ..).symm
    · rfl
  | par =>
    cases d <;> cases s <;> cases t <;> first | rfl | exact (walk_parallel ..).symm
  | cyc => exact (h rfl).elim

lemma orbit_step (M : Labeling I K) (w : Tile) (op : Move) :
    orbit M (w.step op) = orbit M w := by
  by_cases h : op = .cyc
  · subst op
    change value (turn M) w + value (turn (turn M)) w + value (turn (turn (turn M))) w = _
    rw [turn_three]
    unfold orbit
    ac_rfl
  · simp only [orbit,value_step _ _ _ h]

lemma orbit_steps (M : Labeling I K) (w : Tile) (ops : List Move) :
    orbit M (ops.foldl step w) = orbit M w := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons,ih,orbit_step]

end Tile

end
end CommutingLifts
