import CutOverlaps.FixedPhase
import Mathlib.MeasureTheory.Function.Floor

/-! Elementary properties of a translated half-open dyadic grid.
The same real translation is used at every level. -/

noncomputable section
namespace CutOverlaps.Phase

def digit (k : ℕ) (θ t : ℝ) := ⌊(t+θ)/period k⌋

variable {k : ℕ} {θ t u : ℝ}

theorem lower (k : ℕ) (θ t : ℝ) :
    (digit k θ t:ℝ) * period k ≤ t + θ :=
  (le_div_iff₀ (period_pos k)).mp (Int.floor_le _)

theorem upper (k : ℕ) (θ t : ℝ) :
    t + θ < ((digit k θ t:ℝ)+1) * period k :=
  (div_lt_iff₀ (period_pos k)).mp (Int.lt_floor_add_one _)

theorem digit_mono (k : ℕ) (θ : ℝ) : Monotone (digit k θ) :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right (add_le_add h le_rfl) (period_pos k).le)

theorem close (same : digit k θ t = digit k θ u) : |t-u| ≤ period k := by
  have a := lower k θ t
  have b := upper k θ t
  rw [same] at a b
  exact abs_le.mpr ⟨by linarith only [a,upper k θ u],by linarith only [b,lower k θ u]⟩

theorem no_edge {r : ℝ} (far : ¬ near k t θ r) (small : |t-u| ≤ r) :
    digit k θ t = digit k θ u := by
  obtain ⟨lo,hi⟩ := abs_le.mp small
  have p := period_pos k
  rcases lt_trichotomy (digit k θ t) (digit k θ u) with h|h|h
  · have gap : (digit k θ t:ℝ)+1 ≤ digit k θ u := by
      exact_mod_cast (show digit k θ t + 1 ≤ digit k θ u by omega)
    exfalso
    apply far
    refine ⟨digit k θ u,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [lo,lower k θ u]
    linarith only [lo,hi,upper k θ t,mul_le_mul_of_nonneg_right gap p.le]
  · exact h
  have gap : (digit k θ u:ℝ)+1 ≤ digit k θ t := by
    exact_mod_cast (show digit k θ u + 1 ≤ digit k θ t by omega)
  exfalso
  apply far
  refine ⟨digit k θ t,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [lo,hi,lower k θ t]
  linarith only [hi,upper k θ u,mul_le_mul_of_nonneg_right gap p.le]

theorem neighbor_le (small : |t-u| ≤ period k) : digit k θ t ≤ digit k θ u + 1 := by
  by_contra! h
  have gap : (digit k θ u:ℝ)+2 ≤ digit k θ t := by
    exact_mod_cast (show digit k θ u + 2 ≤ digit k θ t by omega)
  have p := mul_le_mul_of_nonneg_right gap (period_pos k).le
  linarith only [p,lower k θ t,upper k θ u,(abs_le.mp small).2]

theorem finer (k : ℕ) : period k = 2*period (k+1) := by
  rw [period,period,Components.tolerance_nat,Components.tolerance_nat,pow_succ]
  ring

theorem coarser_le (same : digit (k+1) θ t = digit (k+1) θ u) :
    digit k θ t ≤ digit k θ u := by
  by_contra! lt
  have gap : (digit k θ u:ℝ)+1 ≤ digit k θ t := by
    exact_mod_cast (show digit k θ u + 1 ≤ digit k θ t by omega)
  have a := (upper k θ u).trans_le (mul_le_mul_of_nonneg_right gap (period_pos k).le)
  have b := lower (k+1) θ u
  have c := upper (k+1) θ t
  rw [same] at c
  have f : (digit (k+1) θ u:ℝ) < 2 * digit k θ t := by
    apply lt_of_mul_lt_mul_right _ (period_pos (k+1)).le
    rw [finer k] at a
    linarith only [a,b]
  have g : digit (k+1) θ u + 1 ≤ 2 * digit k θ t := by
    have : digit (k+1) θ u < 2 * digit k θ t := by exact_mod_cast f
    omega
  have q : (digit (k+1) θ u:ℝ)+1 ≤ 2 * digit k θ t := by exact_mod_cast g
  have d := lower k θ t
  rw [finer k] at d
  linarith only [c,d,mul_le_mul_of_nonneg_right q (period_pos (k+1)).le]

theorem nested {j : ℕ} (le : k ≤ j) (same : digit j θ t = digit j θ u) :
    digit k θ t = digit k θ u := by
  induction j, le using Nat.le_induction with
  | base => exact same
  | succ n _ ih => exact ih (le_antisymm (coarser_le same) (coarser_le same.symm))

end CutOverlaps.Phase
