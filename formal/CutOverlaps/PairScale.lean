import CutOverlaps.PairAnchors
import CutOverlaps.PairGeometry
import CutOverlaps.PairSlopes

/-! Secants of a real word are comparable to its true scale.
The mean-value point saves one factor of the distortion constant. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components TestGeometry Continuations

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {m n : ℕ}
    (s : Interval f) (d : Distortion.Data f segment)

include d in
theorem wordScale_pos (P : Word A n) : 0 < wordScale f P :=
  (scale_bounds d ⟨0,origin⟩ (extend P) n).1

theorem wordScale_le (P : Word A n) {z : ℝ} (hz : z ∈ segment) :
    wordScale f P ≤ d.maximum * ‖deriv (product f P) z‖ := by
  apply csSup_le ((show segment.Nonempty from ⟨0,origin⟩).image _)
  rintro _ ⟨u,hu,rfl⟩
  exact (d.derivatives n (extend P) hz hu).upper

include s in
theorem wordScale_distance (P : Word A n) {x y : ℝ} (hx : x ∈ segment) (hy : y ∈ segment) :
    (wordScale f P / d.maximum) * dist x y ≤ dist (product f P x) (product f P y) ∧
    dist (product f P x) (product f P y) ≤ wordScale f P * dist x y := by
  obtain ⟨z,hz,e⟩ := Swap.secant (Swap.regular s P).smooth hx hy
  have pos := zero_lt_one.trans_le d.large
  rw [e,←Real.norm_eq_abs]
  exact ⟨mul_le_mul_of_nonneg_right ((div_le_iff₀' pos).mpr
    (wordScale_le d P hz)) dist_nonneg,
    mul_le_mul_of_nonneg_right (scale_point d (extend P) n hz) dist_nonneg⟩

include s in
theorem SwapPair.comparison (q : SwapPair f) (W : Word A m) (P : Word A n)
    {x y : ℝ} (hx : x ∈ segment) (hy : y ∈ segment) :
    let value := |q.signal W (product f P x) - q.signal W (product f P y)|
    (q.lo / d.maximum * dist x y) * wordScale f P ≤ value ∧
    value ≤ (q.hi * dist x y) * wordScale f P := by
  obtain ⟨a,b⟩ := wordScale_distance s d P hx hy
  obtain ⟨lo,hi⟩ := q.bound W (Swap.forward s P hx) (Swap.forward s P hy)
  rw [Real.dist_eq (q.signal W _)] at lo hi
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left a q.lo_pos.le).trans lo)
    exact le_of_eq (by ring)
  refine (hi.trans (mul_le_mul_of_nonneg_left b q.hi_pos.le)).trans_eq ?_
  ring

end CutOverlaps.Line
