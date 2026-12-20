import SliceOscillations.Strips.Coordinates
import SliceOscillations.Strips.Pigeon
import SliceOscillations.Strips.Children

/-! Translate the planar first-level count into a subset of thirteen rows,
with arithmetic restrictions on every positive difference. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Strips.Rows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

set_option maxRecDepth 4096

open Pigeon

def Close (u w : ℝ) : Prop := ∃ j : ℤ, |u-j| ≤ w

def Allowed (S : Finset ℕ) (t w : ℝ) : Prop := ∀ k : ℕ, Gap S k → Close (t*k) w

def selected (v : Circle) (y : ℝ) := (hit v y univ 1).image (Coordinates.row v)

theorem rows (v : Circle) (y : ℝ) : Pigeon.Rows (selected v y) := by
  intro i m
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
  exact Coordinates.bounded _ _

theorem card (v : Circle) (y : ℝ) :
    (selected v y).card = count v y univ 1 :=
  Finset.card_image_of_injOn Coordinates.injective

theorem cap (v : Circle) : Children.Cap v 13 := by
  intro y
  rw [← card,← Finset.card_range 13]
  exact Finset.card_le_card fun _ m => Finset.mem_range.mpr (rows v y _ m)

theorem allowed (v : Circle) (y : ℝ) :
    Allowed (selected v y) (Scale.slope v) (Scale.width v) := by
  rintro k ⟨i,p,j,q,e⟩
  obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨b,n,rfl⟩ := Finset.mem_image.mp q
  have t := Coordinates.normalized m n
  obtain ⟨r,g⟩ := Coordinates.natural (Coordinates.col v a) (Coordinates.col v b)
  rw [g,← e,Nat.cast_add,show ∀ x : ℝ, x-(x+k) = -(k:ℝ) by intro;ring,
    abs_neg,show |(k:ℝ)| = k from abs_of_nonneg (Nat.cast_nonneg k)] at t
  exact ⟨r,by rw [Int.cast_natCast,abs_sub_comm]; exact t⟩

theorem between {t w : ℝ} (h : Close t w) {m : ℤ}
    (l : (m:ℝ)+w < t) (r : t+w < (m:ℝ)+1) : False := by
  obtain ⟨j,b⟩ := h
  have p : m < j := by exact_mod_cast (show (m:ℝ) < j by linarith [(abs_le.mp b).2])
  have q : j < m+1 := by exact_mod_cast (show (j:ℝ) < (m:ℝ)+1 by linarith [(abs_le.mp b).1])
  omega

theorem small {t w : ℝ} (h : Close t w) (r : t+w < 1) : t ≤ w := by
  by_contra! l
  exact between h (m := 0) (by simpa using l) (by simpa using r)

end SliceOscillations.Strips.Rows
