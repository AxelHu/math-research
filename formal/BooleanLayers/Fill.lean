import BooleanLayers.Prefix

/-! A cumulative allocation is a concrete splitting into accepted and
rejected atom pieces. The overlap expression is used at arbitrary masses. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {P V : ℝ} {i j : ι}

def fill (P : ℝ) (i : ι) := min (T.p i) (max 0 (P-T.before i))

def score (P : ℝ) := T.overlap P (T.fill P)

def risk (P : ℝ) := 1 - T.score P

theorem fill_nonneg (P : ℝ) (i : ι) : 0 ≤ T.fill P i :=
  le_min (T.pos i).le (le_max_left _ _)

theorem fill_le (P : ℝ) (i : ι) : T.fill P i ≤ T.p i := min_le_left _ _

theorem fill_mono (h : P ≤ V) (i : ι) : T.fill P i ≤ T.fill V i :=
  min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

theorem fill_full (h : T.ending i ≤ P) : T.fill P i = T.p i := by
  unfold ending at h
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem fill_zero (h : P ≤ T.before i) : T.fill P i = 0 := by
  unfold fill
  rw [max_eq_left (sub_nonpos.mpr h),min_eq_right (T.pos i).le]

theorem fill_at (hl : T.before i ≤ P) (hu : P ≤ T.ending i) :
    T.fill P i = P-T.before i := by
  unfold fill
  unfold ending at hu
  rw [max_eq_right (sub_nonneg.mpr hl),min_eq_right (by linarith)]

theorem fill_formula (hl : T.before i ≤ P) (hu : P ≤ T.ending i) (j : ι) :
    T.fill P j = (if j < i then T.p j else 0) +
      (if j = i then P-T.before i else 0) := by
  rcases lt_trichotomy j i with hj|rfl|hj
  · rw [T.fill_full ((T.ending_before hj).trans hl)]
    simp [hj,hj.ne]
  · simp [T.fill_at hl hu]
  · rw [T.fill_zero (hu.trans (T.ending_before hj))]
    simp [hj.not_gt,hj.ne']

theorem feasible_fill (hp : 0 < P) (hu : P ≤ 1) : T.Feasible P (T.fill P) := by
  obtain ⟨i,h₁,h₂⟩ := T.straddling hp hu
  refine ⟨T.fill_nonneg P,T.fill_le P,?_⟩
  simp only [T.fill_formula h₁.le h₂,sum_add_distrib]
  have he : (∑ j, if j = i then P-T.before i else 0) = P-T.before i := by simp
  rw [he]
  change T.before i + (P-T.before i) = P
  ring

theorem fill_endpoint (i : ι) : T.fill (T.ending i) = T.selected (initial i) := by
  funext j
  by_cases h : j ≤ i
  · have he : T.ending j ≤ T.ending i := by
      rcases h.eq_or_lt with rfl|h
      · exact le_rfl
      · exact (T.ending_before h).trans (le_add_of_nonneg_right (T.pos i).le)
    rw [T.fill_full he]
    simp [selected,initial,h]
  · rw [T.fill_zero (T.ending_before (lt_of_not_ge h))]
    simp [selected,initial,h]

theorem delta_initial (i : ι) : T.delta (initial i) = T.risk (T.ending i) := by
  rw [T.delta_overlap (initial_nonempty i),T.initial_size,risk,score,T.fill_endpoint]

theorem score_formula (hl : T.before i ≤ P) (hu : P ≤ T.ending i) :
    T.score P = (∑ j, (if j < i then T.p j else 0) * min (1/P) (T.w j)) +
                 (P-T.before i)*min (1/P) (T.w i) := by
  unfold score overlap
  simp only [T.fill_formula hl hu,add_mul,sum_add_distrib]
  congr 1
  simp [ite_mul]

theorem risk_split (hp : 0 < P) (hu : P ≤ 1) :
    T.risk P = T.splitTV P (T.fill P) :=
  (T.split_overlap hp (T.feasible_fill hp hu)).symm

end BooleanLayers.Table
