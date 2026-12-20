import QuarterSlices.Rows
import SliceOscillations.Certified.Width

/-! The actual projected centres after retaining two omitted digits.
Choose a single minimum among the hits. Both orientations are included. -/

noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace QuarterSlices.Digits

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Strips SliceOscillations.Certified

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def radius (v : Circle) := (6 * Omission.axes (v * spin 1) + Omission.half (v * spin 1)) / 125

theorem tail (v : Circle) (x : Stream) :
    |project v (tiny.b⁻¹ * tiny.code x)| ≤ radius v := by
  let u := v * spin 1
  let z := tiny.b⁻¹ * tiny.code (fun j => x (j+1))
  have e : project u (tiny.digit (x 0) + z) = project u (tiny.digit (x 0)) + project u z := by
    rw [project,project,project,mul_add,Complex.add_re]
  have r : |project u z| ≤ Omission.half u := Omission.tail u _
  rw [Omission.shift,tiny.shift x,System.step,abs_div,abs_of_pos (by norm_num : (0:ℝ)<125)]
  change |project u (tiny.digit (x 0)+z)|/125 ≤ _
  rw [e,radius]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add (Omission.digit u _) r)) (by norm_num)

variable {v : Circle} {y t : ℝ} {a b : Word 1}

theorem centered (p : a ∈ hit v y univ 1) :
    |project v (tiny.digit (a 0))-y| ≤ radius v := by
  obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩ := (hit_iff (n := 1) (w := a) (v := v) (y := y)).mp p
  rw [System.wordMap,System.wordMap,System.step,← difference,
    show tiny.digit (a 0)-(tiny.digit (a 0)+tiny.b⁻¹*tiny.code x) =
      -(tiny.b⁻¹*tiny.code x) by abel]
  rw [project,mul_neg,Complex.neg_re,abs_neg]
  exact tail v x

theorem span (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) :
    |project v (tiny.digit (a 0)) - project v (tiny.digit (b 0))| ≤ 2 * radius v := by
  obtain ⟨l,h⟩ := abs_le.mp (centered p)
  obtain ⟨m,n⟩ := abs_le.mp (centered q)
  exact abs_le.mpr ⟨by linarith only [l,n],by linarith only [h,m]⟩

theorem double_axes (v : Circle) :
    Omission.axes (v * spin 1 * spin 1) =
      (|11753*(v:ℂ).re-10296*(v:ℂ).im| + |10296*(v:ℂ).re+11753*(v:ℂ).im|)/15625 := by
  obtain ⟨e,f⟩ := Chart.components v
  obtain ⟨g,h⟩ := Chart.components (v * spin 1)
  rw [Omission.axes,g,h,e,f,add_div]
  have part (a b : ℝ) :
      -(117*(-(117*a-44*b)/125)-44*(-(44*a+117*b)/125))/125 = (11753*a-10296*b)/15625 ∧
      -(44*(-(117*a-44*b)/125)+117*(-(44*a+117*b)/125))/125 = (10296*a+11753*b)/15625 := by
    constructor <;> ring
  rw [(part _ _).1,(part _ _).2,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<15625)]

theorem second (c : Chart.coordinate v t) (m : |t| ≤ 1) :
    Omission.axes (v * spin 1 * spin 1) = axes 11753 10296 t * Scale.major v / 15625 := by
  rw [double_axes,axes,Scale.major]
  rcases c with h|h
  · have e := mul_le_of_le_one_left (abs_nonneg (v:ℂ).re) m
    rw [h,show 11753*(v:ℂ).re-10296*(t*(v:ℂ).re) = (11753-10296*t)*(v:ℂ).re by ring,
      show 10296*(v:ℂ).re+11753*(t*(v:ℂ).re) = (10296+11753*t)*(v:ℂ).re by ring,
      abs_mul,abs_mul,abs_mul,max_eq_left e,add_mul]
  have e := mul_le_of_le_one_left (abs_nonneg (v:ℂ).im) m
  rw [h,show 11753*(-t*(v:ℂ).im)-10296*(v:ℂ).im =
      -((10296+11753*t)*(v:ℂ).im) by ring,
    show 10296*(-t*(v:ℂ).im)+11753*(v:ℂ).im =
      (11753-10296*t)*(v:ℂ).im by ring,
    abs_neg,abs_mul,abs_mul,abs_mul,abs_neg,max_eq_right e,add_mul]
  ring

theorem width_bound (c : Chart.coordinate v t) (m : |t| ≤ 1) :
    2 * radius v ≤ width t * Scale.major v := by
  have r : 0 < 117-44*t := by linarith [(abs_le.mp m).2]
  have f : Width.cost t = axes 117 44 t := by rw [Width.cost,axes,abs_of_pos r]
  have w := (div_le_iff₀ (Scale.positive v)).mp (Scale.whole v)
  rw [radius,Omission.half,Width.axes c m,f,second c m,width]
  linarith only [w,Scale.positive v]

def signedCol (v : Circle) (a : Word 1) : ℤ :=
  if |(v:ℂ).im| ≤ |(v:ℂ).re| then (Coordinates.X a).val else -((Coordinates.Y a).val:ℤ)

def height (v : Circle) (t : ℝ) (a : Word 1) :=
  (signedCol v a : ℝ) - Coordinates.row v a * t

theorem identity (c : Chart.coordinate v t) (m : |t| < 1) (a b : Word 1) :
    |project v (tiny.digit (a 0)) - project v (tiny.digit (b 0))| =
      |height v t a - height v t b| * Scale.major v := by
  rw [← GPWords.difference]
  change |(v:ℂ).re * ((coord (m := 6) (Coordinates.X a):ℝ) - coord (m := 6) (Coordinates.X b)) -
    (v:ℂ).im * ((coord (m := 6) (Coordinates.Y a):ℝ) - coord (m := 6) (Coordinates.Y b))| = _
  rw [Coordinates.simple,Coordinates.simple]
  rcases c with g|g
  · have q : |(v:ℂ).im| ≤ |(v:ℂ).re| := by
      rw [g,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) m.le
    simp only [height,signedCol,Coordinates.row,if_pos q,Int.cast_natCast,Scale.major,max_eq_left q]
    rw [← abs_mul,g]
    congr 1
    ring
  have u : |(v:ℂ).re| ≤ |(v:ℂ).im| := by
    rw [g,abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) m.le
  have pos := Scale.positive v
  rw [Scale.major,max_eq_right u] at pos
  have q : ¬ |(v:ℂ).im| ≤ |(v:ℂ).re| := by
    rw [g,abs_mul,abs_neg]
    exact not_le.mpr (mul_lt_of_lt_one_left pos m)
  simp only [height,signedCol,Coordinates.row,if_neg q,Int.cast_neg,Int.cast_natCast,
    Scale.major,max_eq_right u]
  rw [← abs_mul,g]
  congr 1
  ring

theorem oriented (c : Chart.coordinate v t) (m : |t| < 1)
    (p : a ∈ hit v y univ 1) (q : b ∈ hit v y univ 1) (h : height v t b ≤ height v t a) :
    ∃ z : ℤ, ((Coordinates.row v a:ℤ)-Coordinates.row v b:ℤ)*t ≤ (z:ℝ) ∧
      (z:ℝ) ≤ ((Coordinates.row v a:ℤ)-Coordinates.row v b:ℤ)*t + width t := by
  have s := (span p q).trans (width_bound c m.le)
  rw [identity c m,abs_of_nonneg (sub_nonneg.mpr h)] at s
  have r := (mul_le_mul_iff_left₀ (Scale.positive v)).mp s
  refine ⟨signedCol v a - signedCol v b, ?_⟩
  push_cast
  unfold height at h r
  constructor <;> linarith only [h,r]

theorem cap {lo hi : Point} {m : ℕ} (p : lo.valid) (q : hi.valid)
    (ok : rowCheck lo hi m) (c : Chart.coordinate v t)
    (l : lo.val < t) (r : t < hi.val) : Children.Cap v m := by
  have w : |t| < 1 := abs_lt.mpr
    ⟨(Point.bounds p).2.1.trans_lt l,r.trans_le (Point.bounds q).2.2⟩
  intro y
  rcases (hit v y univ 1).eq_empty_or_nonempty with h|h
  · simp [GPBranchCount.count,h]
  obtain ⟨b,hb,small⟩ := Finset.exists_min_image _ (height v t) h
  rw [← Rows.card]
  refine bounded_rows p q ok l r (Coordinates.bounded v b) (Rows.rows v y) ?_
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  exact oriented c w ha hb (small a ha)

end QuarterSlices.Digits
