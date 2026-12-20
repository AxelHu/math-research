import WeightedSpectrum.FourClasses

/-! Per-word comparison before grouping. Words in the same group may
have different slopes and different counts of all three types. -/

noncomputable section
namespace WeightedSpectrum.Four.Costs
open Finset
variable {S : System} (C : Costs S) (p : Law)

def tilt (e : Letter) : ℝ := C.budget e ^ 16 * S.factor e ^ 14 * p.prob e

def Test : Prop := ∑ e ∈ alphabet, C.tilt p e ≤ 1

theorem tilt_pos (e : Letter) : 0 < C.tilt p e :=
  mul_pos (mul_pos (pow_pos (C.budget_pos _) _) (pow_pos (S.factor_pos _) _)) (p.pos _)

theorem weight_tilt (w : Word) :
    weight (C.tilt p) w = weight C.budget w ^ 16 * weight S.factor w ^ 14 * weight p.prob w := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [weight_cons, ih, weight_cons, weight_cons, weight_cons, tilt, mul_pow, mul_pow]
    ring

theorem leaf_cost {t : ℕ} {w : Word} (hw : w ∈ S.stops (S.depth*t) (2^t)) :
    ((C.cells (2^t) (S.group w)).card : ℝ)^16 * weight p.prob w ≤
      ((4:ℝ)^16 * (S.b * (2 : ℝ)^t)^14) * weight (C.tilt p) w := by
  obtain ⟨hu,hl⟩ := S.dyadic_stops t hw
  have hC := C.cells_card (by positivity) hu
  have hp := weight_pos p.pos w
  have hb := weight_pos C.budget_pos w
  calc
    _ ≤ (4 * weight C.budget w)^16 * weight p.prob w :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hC _) hp.le
    _ ≤ (4 * weight C.budget w)^16 * weight p.prob w *
        ((S.b * (2 : ℝ)^t) * weight S.factor w)^14 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
    _ = _ := by rw [weight_tilt]; ring

theorem cells_cost (test : C.Test p) (t : ℕ) (i : ℕ × ℕ) :
    ((C.cells (2^t) i).card : ℝ)^16 * S.groupMass p t i ≤
      (4:ℝ)^16 * (S.b * (2 : ℝ)^t)^14 := by
  let K : ℝ := 4^16 * (S.b * (2 : ℝ)^t)^14
  have h0 : ∀ e, 0 ≤ C.tilt p e := fun e => (C.tilt_pos p e).le
  have hk : 0 ≤ K := by unfold K; positivity
  rw [System.groupMass, mul_sum]
  calc
    _ ≤ ∑ w ∈ S.leaves t i, K * weight (C.tilt p) w := by
      refine sum_le_sum fun w hw => ?_
      obtain ⟨hw', he⟩ := mem_filter.mp hw
      rw [← he]
      exact C.leaf_cost p hw'
    _ = K * ∑ w ∈ S.leaves t i, weight (C.tilt p) w := (mul_sum _ _ _).symm
    _ ≤ K := by
      apply mul_le_of_le_one_right hk
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun w _ _ => weight_nonneg h0 w)).trans (S.stops_weight h0 test _ _)

end WeightedSpectrum.Four.Costs
