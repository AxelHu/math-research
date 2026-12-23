import DistinctPressure.DirectRecognition

/-! The path visits increasing marker indices, so partial products
in outermost-first notation have these indices in reverse order. -/

noncomputable section
open Set Filter Metric Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Recovery
local notation "seg" => Icc (0:ℝ) 1

variable {s d D k n : ℕ} {C : Fin s → MarkerChart seg}
    {r M h ε L : ℝ}

def order (s : ℕ) : ℕ → List (Fin s)
  | 0 => []
  | k+1 => if u : k < s then (⟨k,u⟩ : Fin s) :: order s k else order s k

theorem order_next (hk : k < s) :
    order s (k+1) = (⟨k,hk⟩ : Fin s) :: order s k := by
  rw [order,dif_pos hk]

theorem entries (hk : k ≤ s) (i : Fin s) : i ∈ order s k ↔ i.val < k := by
  induction k with
  | zero => simp [order]
  | succ k ih =>
    rw [order_next hk,List.mem_cons,ih (Nat.le_of_succ_le hk),Fin.ext_iff]
    simp only
    omega

theorem unique (hk : k ≤ s) : (order s k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [order_next hk,List.nodup_cons]
    have h := Nat.le_of_succ_le hk
    exact ⟨fun a => lt_irrefl k ((entries h _).mp a),ih h⟩

abbrev Coeff (s d : ℕ) := Fin s × Fin (d+1) → ℝ

abbrev flow (C : Fin s → MarkerChart seg) (d k : ℕ) :=
  markerProduct C (@Fin.val (d+1)) (order s k)

abbrev move (C : Fin s → MarkerChart seg) (d : ℕ) (i : Fin s) :=
  markerProduct C (@Fin.val (d+1)) [i]

theorem flow_step (hk : k < s) (p : Coeff s d) (x : ℝ) :
    flow C d (k+1) (x,p) = move C d ⟨k,hk⟩ (flow C d k (x,p),p) := by
  unfold flow
  rw [order_next hk]
  rfl

def column (p : Coeff s d) (i : Fin s) (j : Fin (d+1)) := p (i,j)

def applyStep (c : MarkerChart seg) (p : Fin (d+1) → ℝ) (x : ℝ) :=
  c.L (c.C x + ∑ j, p j * (c.C x)^j.val)

theorem move_eq (C : Fin s → MarkerChart seg) (i : Fin s) (p : Coeff s d) (x : ℝ) :
    move C d i (x,p) = applyStep (C i) (column p i) x := rfl

end CutOverlaps.History.Recovery
