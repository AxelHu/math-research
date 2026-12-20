import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! The two forced paths in the exceptional eight-line configuration.
Labels are 0,...,7. An edge means that a node is omitted. -/

namespace EvenCotangentTop.Paths

abbrev Vertex := Fin 8
abbrev State := Vertex → Vertex → Bool

def vertices : List Vertex := [0,1,2,3,4,5,6,7]

theorem covered : ∀ v : Vertex, v ∈ vertices := by decide +kernel

def initial : State := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || decide (3 ≤ b))) ||
    (a == 1 && (b == 3 || b == 4)) || (a == 2 && decide (5 ≤ b))

def degree (G : State) (i : Vertex) : Nat := (vertices.filter (G i)).length

def admissible (G : State) : Bool :=
  vertices.all fun i => !(G i i) && decide (2 ≤ degree G i) &&
    vertices.all fun j => G i j == G j i && !(G i j && degree G i == 2 && degree G j == 2)

structure Move where
  source : Vertex
  target : Vertex
  drop : Vertex
  other : Vertex

def edge (i j a b : Vertex) : Bool := (i == a && j == b) || (i == b && j == a)

def replace (G : State) (m : Move) (k : Vertex) : State :=
  fun i j => edge i j m.source m.target || (G i j && !(edge i j m.source k))

def step (G : State) (m : Move) : State := replace G m m.drop

/-- A legal source of degree two, with the other possible removal excluded. -/
def forced (G : State) (m : Move) : Bool :=
  admissible G && degree G m.source == 2 &&
  m.source != m.target && !(G m.source m.target) &&
  m.drop != m.other && G m.source m.drop && G m.source m.other &&
  !(admissible (replace G m m.other)) && admissible (step G m)

def valid : State → List Move → Bool
  | _, [] => true
  | G, m :: tail => forced G m && valid (step G m) tail

def finish : State → List Move → State
  | G, [] => G
  | G, m :: tail => finish (step G m) tail

def pathA : List Move :=
  [⟨3,6,0,1⟩, ⟨4,6,0,1⟩, ⟨5,3,0,2⟩, ⟨7,3,0,2⟩, ⟨0,5,6,1⟩]

def pathB : List Move :=
  [⟨3,5,0,1⟩, ⟨4,5,0,1⟩, ⟨6,3,0,2⟩, ⟨7,3,0,2⟩, ⟨4,6,5,1⟩]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem validA : valid initial pathA = true := by decide +kernel

theorem validB : valid initial pathB = true := by decide +kernel

theorem same : finish initial pathA = finish initial pathB := by
  have h : vertices.all (fun i => vertices.all fun j =>
      finish initial pathA i j == finish initial pathB i j) = true := by decide +kernel
  funext i j
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h i (covered i)) j (covered j))

section Weights

variable {K : Type*} [Field K]

def factor (x : Vertex → Vertex → K) (m : Move) : K :=
  let a := x m.source m.target
  let b := x m.source m.drop
  let c := x m.source m.other
  let fixed := vertices.filter fun j =>
    j != m.source && j != m.target && j != m.drop && j != m.other
  (b-c)/(a-c) * (fixed.map fun j => ((b-x m.source j) / (a-x m.source j))^2).prod

def weight (x : Vertex → Vertex → K) (path : List Move) : K := (path.map (factor x)).prod

/-- This is the interpolation input. The ratio is read in the direction
of the unique admissible move, with the two candidates using one frame. -/
def Transport (x : Vertex → Vertex → K) (value : State → K) : Prop :=
  ∀ G m, forced G m = true → value (step G m) = factor x m * value G

theorem follow {x : Vertex → Vertex → K} {value : State → K} (T : Transport x value)
    {G : State} {path : List Move} (h : valid G path = true) :
    value (finish G path) = weight x path * value G := by
  induction path generalizing G with
  | nil => simp [finish, weight]
  | cons m tail ih =>
    rw [valid, Bool.and_eq_true] at h
    rw [finish, ih h.2, T G m h.1]
    simp [weight, mul_left_comm, mul_assoc]

theorem obstruction {x : Vertex → Vertex → K} {value : State → K}
    (T : Transport x value) (hne : weight x pathA ≠ weight x pathB) :
    value initial = 0 := by
  have h := follow T validA
  rw [same, follow T validB] at h
  exact (mul_eq_mul_right_iff.mp h.symm).resolve_left hne

end Weights

def intercept (i : Vertex) : ℚ := if i.val = 2 then 11 else (i.val : ℚ)^2

def sample (i j : Vertex) : ℚ :=
  (intercept j - intercept i) / ((i.val : ℚ) - (j.val : ℚ))

theorem distinct : ∀ i j k : Vertex, i ≠ j → i ≠ k → j ≠ k → sample i j ≠ sample i k := by
  decide +kernel

theorem ratios :
    weight sample pathA = -661775625 / 968 ∧
    weight sample pathB = 132355125 / 176 := by decide +kernel

theorem different : weight sample pathA ≠ weight sample pathB := by
  rw [ratios.1, ratios.2]
  decide +kernel

end EvenCotangentTop.Paths
