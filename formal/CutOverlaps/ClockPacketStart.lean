import CutOverlaps.ClockPacketBudget
import CutOverlaps.ClockPacketExpected

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components

variable {K : Set unitInterval} {q : Source K} {l m k j v n N : ℕ} {θ e : ℝ}

def allowanceAt (l v n : ℕ) (θ : ℝ) := fee l v n θ + 4

theorem Typical.starting (reg : Typical q (k+m) v n θ)
    (room : 8 ≤ v) {N : ℕ}
    (balanced : pointPrice q (v+N) ≤ pointPrice q v + pointPrice q N + e) (t : ℕ) :
    ∃ j : ℕ, v ≤ j + allowanceAt (k+m) v n θ ∧ j ≤ v ∧
      entropy q.paths univ (start q k m j) (blank _) ≤
        pointPrice q v + allowanceAt (k+m) v n θ + m * price q.ν id ∧
      cmi q.paths (words q.A (k+m))
        ((location q.model (v+N)).pair (Grid.moved (words q.A t) (k+m)))
        (start q k m j) ≤
        e + fee (k+m) N n θ + allowanceAt (k+m) v n θ + t * price q.ν id := by
  have tail' := reg.unread N
  obtain ⟨d,T,price',le,_,B,rare⟩ := reg
  let j := v-d-2
  have h : j+2 = v-d := by unfold j; omega
  have cut : j ≤ v := by omega
  have cmp := mul_le_mul rare (show (j:ℝ)+1 ≤ v+2 by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr cut]) (by positivity) (measureReal_nonneg.trans rare)
  have diff : (v:ℝ) = j + (d:ℝ) + 2 := by exact_mod_cast (show v=j+d+2 by omega)
  have pos : 0 ≤ q.paths.real Tᶜ * (j+1) := by positivity
  have A : (v:ℝ) - j + 2 + (three + (1+q.paths.real Tᶜ * (j+1))) ≤ allowanceAt (k+m) v n θ := by
    unfold allowanceAt fee
    linarith only [price',diff,cmp]
  refine ⟨j,?_,cut,?_,?_⟩
  · linarith only [A,pos,three_nonneg]
  · refine (start_price B h.le cut).trans ?_
    linarith only [A,diff,Nat.cast_nonneg (α := ℝ) d]
  · refine (clock_cost q _ _ _ _).trans (add_le_add ?_ le_rfl)
    exact (residue (start_known q k m j) balanced tail').trans
      (add_le_add le_rfl ((B.right_left (fst _ _) (by omega) (by omega) cut).trans A))

end DistinctPressure.PacketGain.Clock
