import CutOverlaps.PacketGainChargesSingle

/-! Keeping a concrete original product on each old atom allows
unchanged reuse of arbitrarily many copies, including zero-mass
atoms and several spellings of the same product. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

structure Piece (G : Generators σ) where
  length : ℕ
  value : Scale.Support G.family.system length

private theorem empty_mem {α : Type*} [Monoid α] (S : System α) : 1 ∈ S.maps 0 := by
  classical
  simp [System.maps]

def Piece.empty (G : Generators σ) : Piece G :=
  ⟨0,1,empty_mem G.family.system⟩

def Piece.join (x y : Piece G) : Piece G :=
  ⟨x.length + y.length,stitch x.value y.value⟩

def Piece.act (x : Piece G) (z : unitInterval) := x.value.val • z

theorem Piece.join_act (x y : Piece G) (z : unitInterval) :
    (x.join y).act z = x.act (y.act z) := rfl

structure Original (G : Generators σ) (q : Source K) where
  piece : q.A → Piece G
  positive : ∀ a, 0 < (piece a).length
  action : ∀ a, ∀ z : unitInterval, q.f a z = ((piece a).act z : ℝ)

namespace Original
variable {q : Source K} (r : Original G q)

def path : ℕ → Path q.A → Piece G
  | 0, _ => Piece.empty G
  | n+1, w => (path n w).join (r.piece (w n))

def row (v : Word q.A m) := r.path m (MobiusOverlaps.Cuts.extend v)

theorem path_action (n : ℕ) (w : Path q.A) (z : unitInterval) :
    composeMaps q.f n w z = ((r.path n w).act z : ℝ) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [composeMaps,Function.comp_apply,r.action,ih,path,Piece.join_act]

theorem row_action (v : Word q.A m) (z : unitInterval) :
    product q.f v z = ((r.row v).act z : ℝ) :=
  r.path_action m (MobiusOverlaps.Cuts.extend v) z

theorem short : ∃ L : ℕ, ∀ a, (r.piece a).length ≤ L := by
  classical
  exact ⟨Finset.univ.sup (fun i => (r.piece i).length),
    fun a => Finset.le_sup (f := fun i => (r.piece i).length) (Finset.mem_univ a)⟩

theorem row_length {L : ℕ} (short : ∀ a, (r.piece a).length ≤ L) (v : Word q.A m) :
    (r.row v).length ≤ m*L := by
  suffices h : ∀ n w, (r.path n w).length ≤ n*L from h _ _
  intro n w
  induction n with
  | zero => rw [zero_mul]; exact le_rfl
  | succ n ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (short _)

variable [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [Nonempty B]

def realize (G : Generators σ) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (ν : Measure B) [IsProbabilityMeasure ν]
    (fields : B → Piece G) (live : ∀ b, 0 < (fields b).length)
    (slots : ℕ) (pos : 0 < slots) :
    Original G (wordSource G analytic h ν (fun b => (fields b).length)
      (fun b => (fields b).value) live slots pos) where
  piece := fields
  positive := live
  action b z := original_eq G analytic (fields b).value z

end Original
end DistinctPressure.PacketGain
