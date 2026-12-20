import MobiusOverlaps.Pressure

/-! Pressure has a unique zero on the nonnegative axis. The two
possible counts give strictly separated roots even before the
ambient dimension cap. -/

noncomputable section
open Set Real Filter Topology
namespace MobiusOverlaps.Example

theorem log_nine_pos : 0 < log 9 := log_pos (by norm_num)
theorem log_twentyfive_pos : 0 < log 25 := log_pos (by norm_num)

theorem smaller {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) : pressure t < pressure s :=
  (pressure_slope hs ht.le).2.trans_lt
    (sub_lt_self _ (mul_pos log_nine_pos (sub_pos.mpr ht)))

theorem pressure_distance {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (pressure s) (pressure t) ≤ log 25 * dist s t := by
  have aux {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
      dist (pressure x) (pressure y) ≤ log 25 * dist x y := by
    rcases h.eq_or_lt with e|e
    · simp [e]
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr (smaller hx e)),
      abs_of_neg (sub_neg.mpr e)]
    linarith [(pressure_slope hx e.le).1]
  rcases le_total s t with e|e
  · exact aux hs e
  · rw [dist_comm,dist_comm s t]
    exact aux ht e

theorem pressure_continuous : ContinuousOn pressure (Ici 0) := by
  apply Metric.continuousOn_iff.mpr
  intro x hx ε he
  refine ⟨ε / log 25,div_pos he log_twentyfive_pos,?_⟩
  intro y hy h
  apply (pressure_distance hy hx).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ log_twentyfive_pos).mp h

theorem unique_crossing {b : ℝ} (hb : 0 < log 2+b) :
    ∃ x : ℝ, 0 ≤ x ∧ pressure x + b = 0 ∧
      (log 2+b)/log 25 ≤ x ∧ x ≤ (log 2+b)/log 9 ∧
      ∀ y : ℝ, 0 ≤ y → pressure y + b = 0 → y = x := by
  let u := (log 2+b)/log 9
  have hu : 0 < u := div_pos hb log_nine_pos
  have cont : ContinuousOn pressure (Icc 0 u) := pressure_continuous.mono Icc_subset_Ici_self
  have top : pressure u ≤ -b := by
    have h := (pressure_slope le_rfl hu.le).2
    rw [pressure_zero,sub_zero] at h
    have j : u*log 9 = log 2+b := div_mul_cancel₀ _ log_nine_pos.ne'
    linarith
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' hu.le cont
    (show -b ∈ Icc (pressure u) (pressure 0) from ⟨top,by rw [pressure_zero]; linarith⟩)
  refine ⟨x,hx.1,by linarith,?_,hx.2,?_⟩
  · apply (div_le_iff₀ log_twentyfive_pos).mpr
    have h := (pressure_slope le_rfl hx.1).1
    rw [pressure_zero,sub_zero] at h
    linarith
  · intro y hy he
    rcases lt_trichotomy y x with lt|eq|gt
    · linarith [smaller hy lt]
    · exact eq
    · linarith [smaller hx.1 gt]

theorem scaled_crossing {a b : ℝ} (ha : 0 < a) (hb : 0 < log 2+b) :
    ∃ s : ℝ, 0 ≤ s ∧ pressure (a*s) + b = 0 ∧
      ((log 2+b)/a)/log 25 ≤ s ∧ s ≤ ((log 2+b)/a)/log 9 ∧
      ∀ t : ℝ, 0 ≤ t → pressure (a*t) + b = 0 → t = s := by
  obtain ⟨x,hx,e,lo,hi,unique⟩ := unique_crossing hb
  refine ⟨x/a,div_nonneg hx ha.le,by rwa [mul_div_cancel₀ _ ha.ne'],?_,?_,?_⟩
  · rw [div_right_comm]
    exact div_le_div_of_nonneg_right lo ha.le
  · rw [div_right_comm (log 2+b)]
    exact div_le_div_of_nonneg_right hi ha.le
  · intro t ht eq
    exact (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans (unique _ (mul_nonneg ha.le ht) eq))

theorem exponent_gap : log 2/log 9 < (2*log 2)/log 25 := by
  rw [div_lt_div_iff₀ log_nine_pos log_twentyfive_pos]
  have h : log 25 < log 9 * 2 := by
    rw [mul_comm,show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num,←log_pow]
    exact log_lt_log (by norm_num) (by norm_num)
  linarith [mul_lt_mul_of_pos_left h log_two_pos]

end MobiusOverlaps.Example
