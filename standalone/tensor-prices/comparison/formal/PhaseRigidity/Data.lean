module

public import PhaseRigidity.Blocks
public import PhaseRigidity.Classification

@[expose] public section

/-!
# Block equations and the weighted phase graph

All ordered pairs, including the diagonal, are tested. Symmetrizing the
active constraints lets the same formulation handle asymmetric indexing
of cross terms, for example one orientation per unordered pair.
-/

namespace PhaseRigidity

open Matrix

/-- Source and target coordinates, possibly indexed differently on
different component pairs. -/
structure Blocks (V F : Type*) (T : V → V → Type*) where
  source : ∀ x y, T x y → F
  target : ∀ x y, T x y → F

namespace Blocks

variable {V F : Type*} {T : V → V → Type*} [Field F]
variable (B : Blocks V F T)

def Ratio (x y : V) (a : Fˣ) : Prop :=
  ∀ i, B.source x y i = (a : F) * B.target x y i

def Proportional : Prop := ∀ x y, ∃ a, B.Ratio x y a

def Active (x y : V) (a : Fˣ) : Prop :=
  B.Ratio x y a ∧ ∃ i, B.target x y i ≠ 0

def graph : Graph V Fˣ where
  edge x y a := B.Active x y a ∨ B.Active y x a
  symm h := h.symm

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Approx (U : V → Matrix I I F) (d : ℕ) : Prop where
  unit : ∀ x, IsUnit (U x)
  blocks : ∀ x y i, Near (B.source x y i • (1 : Matrix I I F))
    (B.target x y i • ((U x).transpose * U y)) d

structure Exact (U : V → Matrix I I F) : Prop where
  unit : ∀ x, IsUnit (U x)
  blocks : ∀ x y i, B.source x y i • (1 : Matrix I I F) =
    B.target x y i • ((U x).transpose * U y)

def Solves (B : Blocks V F T) (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∃ U : V → Matrix I I F, B.Exact U

variable {B} {U : V → Matrix I I F} {d : ℕ}

theorem Exact.approx (h : B.Exact U) : B.Approx U 0 :=
  ⟨h.unit,fun x y i => near_zero.mpr (h.blocks x y i)⟩

theorem Approx.proportional (h : B.Approx U d) (hs : 2*d < Fintype.card I) :
    B.Proportional :=
  fun x y => proportional_of_near (((isUnit_transpose _).mpr (h.unit x)).mul (h.unit y))
    hs (h.blocks x y)

theorem Approx.graph (h : B.Approx U d) : B.graph.Approx U d := by
  refine ⟨h.unit,fun x y a he => ?_⟩
  rcases he with ⟨ha,hi⟩ | ⟨ha,hi⟩
  · exact near_for_active (h.blocks x y) ha hi
  have hh := (near_for_active (h.blocks y x) ha hi).transpose
  rwa [transpose_mul,transpose_transpose] at hh

theorem exact_iff [Nonempty I] : B.Exact U ↔ B.Proportional ∧ B.graph.Exact U := by
  constructor
  · intro h
    refine ⟨h.approx.proportional (by simp [Fintype.card_pos]),h.unit,?_⟩
    exact fun _ _ _ he => near_zero.mp (h.approx.graph.edge he)
  rintro ⟨hp,h⟩
  refine ⟨h.unit,fun x y i => ?_⟩
  obtain ⟨a,ha⟩ := hp x y
  by_cases hi : B.target x y i = 0
  · rw [ha i,hi,mul_zero,zero_smul,zero_smul]
  have he : B.graph.edge x y a := Or.inl ⟨ha,i,hi⟩
  rw [ha i,h.edge he,smul_smul,mul_comm (a : F)]

theorem solves_iff_graph [Nonempty I] :
    B.Solves I ↔ B.Proportional ∧ B.graph.Solves I := by
  constructor
  · rintro ⟨U,h⟩
    exact ⟨(exact_iff.mp h).1,U,(exact_iff.mp h).2⟩
  rintro ⟨hp,U,h⟩
  exact ⟨U,exact_iff.mpr ⟨hp,h⟩⟩

variable [Fintype F]

theorem solves_iff [Nonempty I] :
    B.Solves I ↔ B.Proportional ∧ B.graph.Balanced ∧
      (Even (Fintype.card I) ∨ B.graph.OddSquare) := by
  rw [solves_iff_graph,Graph.solves_iff]

theorem solves_two_iff : B.Solves (Fin 2) ↔ B.Proportional ∧ B.graph.Balanced := by
  rw [solves_iff_graph,Graph.solves_two_iff]

theorem Approx.two [Fintype V] (h : B.Approx U d)
    (hs : 4 * Fintype.card V * d < Fintype.card I) : B.Solves (Fin 2) := by
  rw [solves_two_iff]
  constructor
  · intro x y
    have h₁ : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    have h₂ := Nat.mul_le_mul_right d (show 2 ≤ 4 * Fintype.card V by omega)
    exact h.proportional (h₂.trans_lt hs) x y
  apply h.graph.balanced
  exact lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hs

theorem rank_obstruction [Fintype V] (fail : ¬ B.Solves (Fin 2)) (h : B.Approx U d) :
    Fintype.card I ≤ 4 * Fintype.card V * d :=
  le_of_not_gt (fun hs => fail (h.two hs))

end Blocks

end PhaseRigidity
