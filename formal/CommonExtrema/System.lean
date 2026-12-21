import CommonExtrema.Calibration

/-!
# The original finite recurrence

Index zero is the first nonroot mass, so the paper's m is n + 1.
The uniqueness assertion allows a competing shooting parameter anywhere
in (0,1), not just on the compact interval used in the construction.
-/

open Finset Set
noncomputable section

namespace CommonExtrema

def quotient (r x : ℝ) := x * (r^2-(1-x)^2) / (2*r*(1-x))

structure CriticalData (n : ℕ) (r : ℝ) (x : ℕ → ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  first : x 0 = 1-r
  band : ∀ i < n, x i ∈ Ico (1-r) 1
  next : ∀ i < n, 0 < i → quotient r (x i) = Real.sqrt (area x i)
  sum : total x n = 1 - Real.sqrt (1 - r^2/4)

theorem critical_data {n : ℕ} (hn : 0 < n) :
    CriticalData n (rate n) (criticalMass n) := by
  have hr := (rate_spec hn).1
  refine ⟨by linarith [hr.1], rate_lt_one hn, cellMass_zero hr, ?_,
    fun i _ _ => threshold_equation hn i, ?_⟩
  · intro i hi
    exact ⟨(cellMass_bounds hr i).1,
      (mass_le_total (x := criticalMass n) (fun j _ => (criticalMass_pos hn j).le) hi).trans_lt
        ((critical_total_lt hn).trans (by norm_num))⟩
  · exact eq_sub_of_add_eq (critical_total hn)

theorem critical_unique {n : ℕ} (hn : 0 < n) {r : ℝ} {x : ℕ → ℝ}
    (h : CriticalData n r x) : r = rate n ∧ ∀ i < n, x i = criticalMass n i := by
  have hroot : 1/2 < Real.sqrt (1 - r^2/4) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [h.pos,h.lt])
  have hx : ∀ i < n, 0 < x i := fun i hi => (sub_pos.mpr h.lt).trans_le (h.band i hi).1
  have hr : r ∈ parameters := by
    have hfirst := mass_le_total (fun i hi => (hx i hi).le) hn
    exact ⟨by linarith [h.sum,h.first],h.lt.le⟩
  have he : ∀ i < n, cellMass r i = x i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hi0 : i = 0
      · rw [hi0, cellMass_zero hr, h.first]
      have hb := h.band i hi
      have harea : area (cellMass r) i = area x i := Finset.sum_congr rfl fun j hj =>
        congrArg (fun z : ℝ => z^2) (ih j (Finset.mem_range.mp hj)
          ((Finset.mem_range.mp hj).trans hi))
      have hd : 0 < 2*r*(1-x i) :=
        mul_pos (mul_pos (by norm_num) h.pos) (sub_pos.mpr hb.2)
      have hq := (div_eq_iff hd.ne').mp (h.next i hi (Nat.pos_of_ne_zero hi0))
      apply step_unique hr (height_nonneg r i) ⟨hb.1,hb.2.le⟩
      rw [height_eq,harea]
      unfold equation
      linarith only [hq]
  have hsum : total (cellMass r) n = total x n :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
  have hd : difference n r = 0 := by rw [difference,hsum,h.sum]; ring
  have hrn := rate_unique hn hr hd
  refine ⟨hrn.symm, fun i hi => ?_⟩
  rw [criticalMass,hrn,he i hi]

/-- Complete existence and uniqueness in the variables of the paper. -/
theorem threshold_solved (n : ℕ) (hn : 0 < n) :
    ∃ r x, CriticalData n r x ∧ ∀ r' x', CriticalData n r' x' →
      r' = r ∧ ∀ i < n, x' i = x i :=
  ⟨rate n, criticalMass n, critical_data hn, fun _ _ h => critical_unique hn h⟩

theorem prefix_increment {n : ℕ} (hn : 0 < n) (i : ℕ) :
    criticalMass n i * (1-criticalMass n i) =
      rate n * (Real.sqrt (area (criticalMass n) (i+1)) -
        Real.sqrt (area (criticalMass n) i)) := by
  unfold criticalMass
  rw [← height_eq,← height_eq]
  exact step_balance (rate_spec hn).1 (height_nonneg _ _)

end CommonExtrema
