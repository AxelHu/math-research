import BooleanLayers.Fill

/-! The exact cost of departing from the sorted prefix. A positive gap in
the likelihood ratios forces agreement off the tied level. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {P : ℝ} {x : ι → ℝ} {i : ι}

def rowLoss (P : ℝ) (x : ι → ℝ) (i j : ι) :=
  (T.fill P j - x j) * (min (1/P) (T.w j) - min (1/P) (T.w i))

theorem endpoint_ratio (hp : 0 < P) (hu : P ≤ T.ending i) : T.w i < 1/P := by
  apply (lt_div_iff₀ hp).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hu (T.positive i).le).trans_lt (T.end_strict i)

theorem row_nonneg (hl : T.before i ≤ P) (hu : P ≤ T.ending i)
    (hx : T.Feasible P x) (j : ι) : 0 ≤ T.rowLoss P x i j := by
  unfold rowLoss
  rcases lt_trichotomy j i with h|rfl|h
  · rw [T.fill_full ((T.ending_before h).trans hl)]
    exact mul_nonneg (sub_nonneg.mpr (hx.cap j))
      (sub_nonneg.mpr (min_le_min le_rfl (T.antitone h.le)))
  · rw [sub_self,mul_zero]
  · rw [T.fill_zero (hu.trans (T.ending_before h))]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx.nonneg j))
      (sub_nonpos.mpr (min_le_min le_rfl (T.antitone h.le)))

theorem row_sum (hp : 0 < P) (hP : P ≤ 1) (hx : T.Feasible P x) (i : ι) :
    ∑ j, T.rowLoss P x i j = T.score P - T.overlap P x := by
  have e (j : ι) : T.rowLoss P x i j =
      (T.fill P j * min (1/P) (T.w j) - x j * min (1/P) (T.w j)) -
      (T.fill P j-x j)*min (1/P) (T.w i) := by
    unfold rowLoss
    ring
  unfold score overlap
  simp only [e,sum_sub_distrib,← sum_mul,(T.feasible_fill hp hP).total,
    hx.total,sub_self,zero_mul,sub_zero]

theorem rearrange (hp : 0 < P) (hP : P ≤ 1) (hx : T.Feasible P x) :
    T.overlap P x ≤ T.score P := by
  obtain ⟨i,h₁,h₂⟩ := T.straddling hp hP
  apply sub_nonneg.mp
  rw [← T.row_sum hp hP hx i]
  exact sum_nonneg (fun j _ => T.row_nonneg h₁.le h₂ hx j)

theorem prefix_minimum (hp : 0 < P) (hP : P ≤ 1) (hx : T.Feasible P x) :
    T.risk P ≤ T.splitTV P x := by
  rw [T.split_overlap hp hx,risk]
  exact sub_le_sub_left (T.rearrange hp hP hx) _

theorem event_bound {A : Finset ι} (ha : A.Nonempty) : T.risk (T.size A) ≤ T.delta A := by
  rw [← T.split_selected]
  exact T.prefix_minimum (T.size_pos ha) (T.size_le A) (T.feasible_selected A)

theorem optimal_rows (hp : 0 < P) (hl : T.before i ≤ P) (hu : P ≤ T.ending i)
    (hx : T.Feasible P x) (he : T.splitTV P x = T.risk P)
    (j : ι) (hne : T.p j ≠ T.p i) : x j = T.fill P j := by
  have hP := hu.trans (T.ending_le i)
  have hs : ∑ j, T.rowLoss P x i j = 0 := by
    rw [T.row_sum hp hP hx]
    rw [T.split_overlap hp hx,risk] at he
    linarith only [he]
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => T.row_nonneg hl hu hx k)).mp hs
  have h := hz j (mem_univ j)
  unfold rowLoss at h
  have h₁ := T.endpoint_ratio hp hu
  rw [min_eq_right h₁.le] at h
  rcases mul_eq_zero.mp h with e|e
  · exact (sub_eq_zero.mp e).symm
  · have h₂ := sub_eq_zero.mp e
    rcases le_total (1/P) (T.w j) with hj|hj
    · rw [min_eq_left hj] at h₂
      exact (h₁.ne h₂.symm).elim
    · rw [min_eq_right hj] at h₂
      exact (hne ((T.same j i).mp h₂)).elim

end BooleanLayers.Table
