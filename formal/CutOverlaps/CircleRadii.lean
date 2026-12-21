import CutOverlaps.CircleRoots

/-! The admissible radii form an interval of definite
width. A grid with more points than the number of roots
gives quantitative clearance on the entire circle. -/

noncomputable section
open Finset Metric
namespace CutOverlaps.Barrier

variable {r d h : ℝ} {a : ℂ} {n : ℕ}

theorem spaced (s : Finset ℂ) (few : s.card ≤ n)
    (p : 0 < h) (a : ℂ) (d : ℝ) :
    ∃ j ∈ range (n+1), ∀ w ∈ s, h ≤ |d + (3*(j:ℝ)+1)*h - dist w a| := by
  by_contra! all
  choose! u member close using all
  obtain ⟨i,hi,j,hj,lt,eq⟩ := repeated (Nat.lt_succ_of_le few) u member
  have left := (abs_lt.mp (close i hi)).1
  have right := (abs_lt.mp (close j hj)).2
  rw [←eq] at right
  have step : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt lt
  nlinarith only [left,right,mul_le_mul_of_nonneg_right step p.le,p]

def margin (n : ℕ) := 12 * (n*n+1)

theorem margin_pos (n : ℕ) : 0 < (margin n : ℝ) := by
  unfold margin
  positivity

theorem avoid (s : Finset ℂ) (few : s.card ≤ n*n)
    (pos : 0 < r) (a : ℂ) (d : ℝ) :
    ∃ R : ℝ, d < R ∧ R ≤ d+r/2 ∧ ∀ z ∈ sphere a R, ∀ w ∈ s,
      r/(margin n : ℝ) ≤ dist z w := by
  have pm := margin_pos n
  let h := r/(margin n : ℝ)
  have p : 0 < h := div_pos pos pm
  obtain ⟨j,hj,far⟩ := spaced s few p a d
  refine ⟨d+(3*(j:ℝ)+1)*h,lt_add_of_pos_right d (by positivity),?_,?_⟩
  · gcongr
    have size : (j:ℝ) ≤ n*n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show h = r / (margin n : ℝ) from rfl,←mul_div_assoc,div_le_iff₀ pm]
    unfold margin
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right size pos.le,pos]
  intro z hz w hw
  refine (far w hw).trans ?_
  rw [←show dist z a = d+(3*(j:ℝ)+1)*h from mem_sphere.mp hz]
  exact abs_dist_sub_le _ _ _

end CutOverlaps.Barrier
