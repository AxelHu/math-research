import CutOverlaps.Predictable
import CutOverlaps.Normalized

/-! Pointwise control of the information gained by a finite
exterior label. Null cells are excluded only in the integration
step. The bound retains the actual surprise of the word. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def words (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (n : ℕ) :
    Cells (Path A) :=
  Cells.byLabel (block 0 n) (cylinder_measurable _) (Set.finite_univ.subset (subset_univ _))

def entropyOf (p : Process A) (X : Cells (Path A)) :=
  Cells.entropy p.law univ X (Cells.trivialCells A)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem one_score (p : Process A) (X : Cells (Path A)) (x : Path A) :
    Cells.score p.law univ X (Cells.trivialCells A) x = bits (p.law.real (X.atPoint x)) := by
  simp [Cells.score,Cells.pointCost,Cells.pair,Cells.trivialCells,bits]

theorem word_score (p : Process A) (n : ℕ) (x : Path A) :
    Cells.score p.law univ (words A n) (Cells.trivialCells A) x = information p n x :=
  one_score p _ x

theorem gain_ordinary {u v w D : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : 0 < D) (e : w ≤ D*u*v) :
    bits u - (bits w - bits v) ≤ Real.log D / Real.log 2 := by
  have h := Real.log_le_log hw e
  rw [Real.log_mul (mul_pos hd hu).ne' hv.ne',Real.log_mul hd.ne' hu.ne'] at h
  unfold bits
  rw [←sub_div,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) log_two_pos.le

theorem gain_point (p : Process A) {n : ℕ} {D L : ℝ}
    (hD : 1 ≤ D) (hL : 0 ≤ L) (F : Cells (Path A)) (x : Path A)
    (live : 0 < p.law.real ((F.pair (words A n)).atPoint x)) :
    information p n x - Cells.score p.law univ (words A n) F x ≤
      Real.log D / Real.log 2 + L * bit (overpredicted p n F D) x +
        spill (information p n) L x := by
  let w := block 0 n x
  let S := F.atPoint x
  let b := p.law.real (S ∩ wordEvent w)
  have e : 0 < b := live
  have bu : b ≤ wordProb p w := measureReal_mono inter_subset_right
  have bv : b ≤ p.law.real S := measureReal_mono inter_subset_left
  have a : 0 ≤ Real.log D / Real.log 2 := div_nonneg (Real.log_nonneg hD) log_two_pos.le
  have z : Cells.score p.law univ (words A n) F x = bits b - bits (p.law.real S) := by
    rw [Cells.score,Cells.pointCost,Cells.pointCost,univ_inter,univ_inter]
    rfl
  rw [z]
  by_cases hx : x ∈ overpredicted p n F D
  · rw [show bit (overpredicted p n F D) x = 1 from indicator_of_mem hx _,mul_one]
    have m : bits (p.law.real S) ≤ bits b :=
      div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log e bv)) log_two_pos.le
    unfold spill
    split <;> linarith
  · rw [show bit (overpredicted p n F D) x = 0 from indicator_of_notMem hx _,mul_zero,add_zero]
    have c : b ≤ D * wordProb p w * p.law.real S := by
      apply le_of_not_gt
      intro u
      apply hx
      have h : favoured p D S w := by
        rw [favoured,inter_comm]
        exact u
      exact mem_iUnion₂.mpr ⟨S,F.finite.mem_toFinset.mpr (mem_range_self x),F.mem x,h⟩
    refine (gain_ordinary (e.trans_le bu) (e.trans_le bv) e (zero_lt_one.trans_le hD)
      c).trans (le_add_of_nonneg_right ?_)
    unfold spill
    split
    · exact information_nonneg _ _ _
    · exact le_rfl

end CutOverlaps
