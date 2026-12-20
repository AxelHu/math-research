import SliceOscillations.Certified.Chart
import SliceOscillations.Certified.Omission

/-! Row differences obey the refined strip estimate in either sign of the quarter-turn chart. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Signed

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Scale Coordinates

def width (v : Circle) := (2 * Omission.half v) / Scale.major v

variable {v : Circle} {y : ℝ} {a b : Word 1}

theorem abs_grid (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    abs (|(v:ℂ).re| * |((Coordinates.X a).val:ℝ) - (Coordinates.X b).val| -
      |(v:ℂ).im| * |((Coordinates.Y a).val:ℝ) - (Coordinates.Y b).val|) ≤ 2 * Omission.half v := by
  have h := Omission.strip p q
  rw [← GPWords.difference] at h
  change |(v:ℂ).re * ((coord (m := 6) (Coordinates.X a):ℝ) - coord (m := 6) (Coordinates.X b)) -
    (v:ℂ).im * ((coord (m := 6) (Coordinates.Y a):ℝ) - coord (m := 6) (Coordinates.Y b))| ≤ 2 * Omission.half v at h
  rw [simple,simple] at h
  rw [← abs_mul,← abs_mul]
  exact (abs_abs_sub_abs_le _ _).trans h

theorem norm_grid (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    abs (major v * |(col v a:ℝ)-col v b| - minor v * |(row v a:ℝ)-row v b|) ≤ 2 * Omission.half v := by
  by_cases h : |(v:ℂ).im| ≤ |(v:ℂ).re|
  · simp only [row,col,if_pos h,major,minor,max_eq_left h,min_eq_right h]
    exact abs_grid p q
  have l := le_of_not_ge h
  simp only [row,col,if_neg h,major,minor,max_eq_right l,min_eq_left l]
  rw [abs_sub_comm]
  exact abs_grid p q

theorem normalized (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    abs (|(col v a:ℝ)-col v b| - Scale.slope v * |(row v a:ℝ)-row v b|) ≤ Signed.width v := by
  have t := div_le_div_of_nonneg_right (norm_grid p q) (positive v).le
  have e : |(col v a:ℝ)-col v b| - Scale.slope v * |(row v a:ℝ)-row v b| =
      (major v * |(col v a:ℝ)-col v b| - minor v * |(row v a:ℝ)-row v b|) / major v := by
    change _ - minor v / major v * _ = _
    have m := (positive v).ne'
    field_simp
  rw [e,abs_div,abs_of_pos (positive v)]
  exact t

theorem allowed (v : Circle) (y : ℝ) :
    Rows.Allowed (Rows.selected v y) (Scale.slope v) (Signed.width v) := by
  rintro k ⟨i,p,j,q,e⟩
  obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨b,n,rfl⟩ := Finset.mem_image.mp q
  have t := normalized m n
  obtain ⟨r,g⟩ := Coordinates.natural (Coordinates.col v a) (Coordinates.col v b)
  rw [g,← e,Nat.cast_add,show ∀ x : ℝ, x-(x+k) = -(k:ℝ) by intro;ring,
    abs_neg,show |(k:ℝ)| = k from abs_of_nonneg (Nat.cast_nonneg k)] at t
  exact ⟨r,by rw [Int.cast_natCast,abs_sub_comm]; exact t⟩

theorem signed {t : ℝ} (c : Chart.coordinate v t) (b : |t| ≤ 1) (y : ℝ) :
    Rows.Allowed (Rows.selected v y) t (Signed.width v) := by
  have a := allowed v y
  rw [Chart.folded b c] at a
  rcases le_total 0 t with h|h
  · rwa [abs_of_nonneg h] at a
  rw [abs_of_nonpos h] at a
  intro k m
  obtain ⟨j,r⟩ := a k m
  refine ⟨-j,?_⟩
  rw [Int.cast_neg,show t*k-(-(j:ℝ)) = -(-t*k-j) by ring,abs_neg]
  exact r

end SliceOscillations.Certified.Signed
