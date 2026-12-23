import CutOverlaps.PlaceSelectSplitJoin

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

namespace Sep
variable (p : Sep d a) {c : ℝ}

theorem restart_cost (n k : ℕ) (i : (p.restart n k).X) :
    k*(n:ℝ) ≤ loss φ I ((p.restart n k).word i) ∧
      loss φ I ((p.restart n k).word i) ≤ k*n + k*(p.extra+toll d) := by
  induction k with
  | zero =>
    revert i
    simp [restart,Draw.unit,empty d]
  | succ k ih =>
    revert i
    rw [restart]
    rintro ⟨i,j⟩
    let U := (p.stop n).word i
    let V := (p.restart n k).word j
    change _ ≤ loss φ I (U ++ V) ∧ loss φ I (U ++ V) ≤ _
    have first : n ≤ loss φ I U ∧ loss φ I U ≤ n+p.extra := p.cost n i
    have rest : k*(n:ℝ) ≤ loss φ I V ∧ loss φ I V ≤ k*n+k*(p.extra+toll d) := ih j
    rw [Nat.cast_succ]
    exact ⟨by linarith only [first.1,rest.1,cost_lower d U V],by
      linarith only [first.2,rest.2,cost_upper d U V]⟩

theorem restart_disjoint (n k : ℕ) : (p.restart n k).separated φ I := by
  induction k with
  | zero => simp [restart,Draw.separated,Draw.unit]
  | succ k ih =>
    rw [restart]
    exact Draw.separated_append (d := d) (p.disjoint n) ih

theorem restart_info (pos : 0 ≤ a) (n k : ℕ) :
    a*(k*n:ℝ) ≤ Dictionary.price (p.restart n k).ν id := by
  rw [Draw.price]
  induction k with
  | zero => simp [restart]
  | succ k ih =>
    rw [restart,Draw.info_append,Nat.cast_succ]
    linarith only [ih,(p.stop n).info_lower (p.light pos n)]

variable {g : List A → ℝ}

theorem walk_balanced (ok : ∀ U, p.toDraw.BalancedAt g c U)
    (n k : ℕ) (U : List A) : (p.walk n U k).BalancedAt g c U := by
  induction k generalizing U with
  | zero => rw [walk]; exact Draw.unit_balanced _
  | succ k ih =>
    rw [walk]
    split
    · exact Draw.unit_balanced _
    exact Draw.chain_balanced _ (ok U) (fun i => ih _)

theorem restart_balanced (ok : ∀ U, p.toDraw.BalancedAt g c U)
    (n k : ℕ) (U : List A) : (p.restart n k).BalancedAt g c U := by
  induction k generalizing U with
  | zero => rw [restart]; exact Draw.unit_balanced _
  | succ k ih =>
    rw [restart]
    have firstBlock : (p.stop n).BalancedAt g c U := by
      let f := fun V => g (U ++ V)
      have step (V : List A) : p.toDraw.BalancedAt f c V := by
        simpa only [Draw.BalancedAt,List.append_assoc,f] using ok (U ++ V)
      have h := p.walk_balanced step n n []
      simp only [Draw.BalancedAt,List.nil_append,f,List.append_nil] at h
      exact h
    exact Draw.append_balanced _ firstBlock ih

end Sep

end Split

end CutOverlaps.History.Sets
