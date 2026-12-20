import SliceOscillations.Strips.Scale

/-! For any two hits the difference of row indices times the normalized
slope is close to an integer. Distinct hits occupy distinct rows. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Coordinates

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

set_option maxRecDepth 4096

open Scale

def X (w : Word 1) : Fin 13 := (GaussianPins.pair 6 (w 0)).1

def Y (w : Word 1) : Fin 13 := (GaussianPins.pair 6 (w 0)).2

def row (v : Circle) (w : Word 1) : ℕ :=
  if |(v:ℂ).im| ≤ |(v:ℂ).re| then (Y w).val else (X w).val

def col (v : Circle) (w : Word 1) : ℕ :=
  if |(v:ℂ).im| ≤ |(v:ℂ).re| then (X w).val else (Y w).val

theorem bounded (v : Circle) (w : Word 1) : row v w < 13 := by
  unfold row
  split <;> exact Fin.isLt _

theorem together {a b : Word 1} {v : Circle}
    (p : row v a = row v b) (q : col v a = col v b) : a = b := by
  have t : a 0 = b 0 := by
    apply (GaussianPins.pair 6).injective
    by_cases h : |(v:ℂ).im| ≤ |(v:ℂ).re|
    · simp only [row,col,if_pos h] at p q
      exact Prod.ext (Fin.ext q) (Fin.ext p)
    simp only [row,col,if_neg h] at p q
    exact Prod.ext (Fin.ext p) (Fin.ext q)
  funext i
  rw [Subsingleton.elim i 0,t]

theorem simple (a b : Fin 13) :
    ((coord (m := 6) a:ℝ) - coord (m := 6) b) = (a.val:ℝ) - b.val := by
  simp [coord]

variable {v : Circle} {y : ℝ} {a b : Word 1}

theorem abs_grid (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    abs (|(v:ℂ).re| * |((X a).val:ℝ) - (X b).val| -
      |(v:ℂ).im| * |((Y a).val:ℝ) - (Y b).val|) ≤ 17/124 := by
  have h := Tail.strip p q
  rw [← GPWords.difference] at h
  change |(v:ℂ).re * ((coord (m := 6) (X a):ℝ) - coord (m := 6) (X b)) -
    (v:ℂ).im * ((coord (m := 6) (Y a):ℝ) - coord (m := 6) (Y b))| ≤ 17/124 at h
  rw [simple,simple] at h
  rw [← abs_mul,← abs_mul]
  exact (abs_abs_sub_abs_le _ _).trans h

theorem norm_grid (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    abs (major v * |(col v a:ℝ)-col v b| - minor v * |(row v a:ℝ)-row v b|) ≤ 17/124 := by
  by_cases h : |(v:ℂ).im| ≤ |(v:ℂ).re|
  · simp only [row,col,if_pos h,major,minor,max_eq_left h,min_eq_right h]
    exact abs_grid p q
  have l := le_of_not_ge h
  simp only [row,col,if_neg h,major,minor,max_eq_right l,min_eq_left l]
  rw [abs_sub_comm]
  exact abs_grid p q

theorem normalized (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    abs (|(col v a:ℝ)-col v b| - Scale.slope v * |(row v a:ℝ)-row v b|) ≤ width v := by
  have t := div_le_div_of_nonneg_right (norm_grid p q) (positive v).le
  have e : |(col v a:ℝ)-col v b| - Scale.slope v * |(row v a:ℝ)-row v b| =
      (major v * |(col v a:ℝ)-col v b| - minor v * |(row v a:ℝ)-row v b|) / major v := by
    change _ - minor v / major v * _ = _
    have m := (positive v).ne'
    field_simp
  rw [e,abs_div,abs_of_pos (positive v)]
  exact t

theorem natural (a b : ℕ) : ∃ k : ℕ, |(a:ℝ)-b| = k := by
  rcases le_total a b with h|h
  · exact ⟨b-a,by rw [Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]⟩
  exact ⟨a-b,by rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]⟩

theorem injective : Set.InjOn (row v) (hit v y univ 1) := by
  intro a p b q h
  have g := (normalized p q).trans (whole v)
  rw [h,sub_self,abs_zero,mul_zero,sub_zero,abs_abs] at g
  obtain ⟨k,r⟩ := natural (col v a) (col v b)
  rw [r] at g
  have z : k = 0 := by
    by_contra ne
    have u : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
    linarith
  rw [z,Nat.cast_zero,abs_eq_zero,sub_eq_zero] at r
  exact together h (by exact_mod_cast r)

end SliceOscillations.Strips.Coordinates
