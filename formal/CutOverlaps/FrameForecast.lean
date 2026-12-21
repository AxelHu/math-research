import CutOverlaps.FrameInterior

/-! A shifted high-variance test is settled at its physical level.
Its exact conditional mean is the probability charged by the
finite one-copy estimate. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open MeasureTheory Real Cells
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (η : ℝ) (D s t : ℕ) (x : Samples p)

def hit (t : ℕ) (x : Samples p) :=
  History.indicator (w.gate p θ η t)ᶜ x

def shifted := if w.interior p D t x then w.hit p θ η (t+s) x else 0

def quoted := if w.interior p D t x then w.priceChance p θ t x (t+s) η else 0

theorem hit_unit : 0 ≤ w.hit p θ η t x ∧ w.hit p θ η t x ≤ 1 := by
  unfold hit History.indicator
  split <;> simp

theorem shifted_unit : 0 ≤ w.shifted p θ η D s t x ∧ w.shifted p θ η D s t x ≤ 1 := by
  unfold shifted
  split
  · exact w.hit_unit p θ η _ _
  simp

theorem shifted_visible :
    History.adapted (w.shifted p θ η D s) (w.history p θ) (s := s) := by
  intro u a b hb
  simp only [shifted,w.interior_known p D u a θ hb,hit,History.indicator,
    Set.mem_compl_iff,w.gate_eq p θ η hb]

theorem quoted_eq :
    History.forecast (Narrow.copies p) (w.history p θ) (w.shifted p θ η D s) t x =
      w.quoted p θ η D s t x := by
  let C := (w.history p θ t).atPoint x
  rw [History.forecast,quoted]
  by_cases h : w.interior p D t x
  · have eq : Set.EqOn (w.shifted p θ η D s t) (w.hit p θ η (t+s)) C := by
      intro y hy
      exact if_pos ((w.interior_known p D t x θ hy).mpr h)
    rw [if_pos h,Predict.mean,setIntegral_congr_fun ((w.history p θ t).meas x) eq]
    exact History.average _ C _
  have eq : Set.EqOn (w.shifted p θ η D s t) (fun _ => 0) C := by
    intro y hy
    exact if_neg (mt (w.interior_known p D t x θ hy).mp h)
  rw [if_neg h,Predict.mean,setIntegral_congr_fun ((w.history p θ t).meas x) eq,
    integral_zero,zero_div]

end CutOverlaps.Dictionary.Frames
