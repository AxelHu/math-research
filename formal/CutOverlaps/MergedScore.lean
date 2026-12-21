import CutOverlaps.MergedPair

/-! On a good prefix the second spelling carries at least
a fixed fraction of the mass of the first. A sample with the
first spelling then has a positive conditional information cost
even after revealing the merged label. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
namespace CutOverlaps.PairReader
open Cells Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {a b : ℕ} {u v : Word A a} {x : Path A} {κ : ℝ} (p : Process A)

theorem merged_mass (ne : u ≠ v) (pos : 0 < κ) (ends : block b a x = u)
    (good : p.good a κ (block 0 b x)) :
    (1+κ) * p.law.real ((words A (b+a)).atPoint x) ≤
      p.law.real ((label u v b).atPoint x) := by
  obtain ⟨apart,sub⟩ := alternatives u v ne ends
  have sum := measureReal_mono (μ := p.law) sub
  rw [measureReal_union apart (((words A b).meas x).inter (cylinder_measurable _ v))] at sum
  have le : p.law.real ((words A (b+a)).atPoint x) ≤ p.law.real ((words A b).atPoint x) :=
    measureReal_mono (((forget u v b).trans (keeps u v b)) x)
  rw [add_mul,one_mul]
  refine le_trans (add_le_add le_rfl ?_) sum
  exact (mul_le_mul_of_nonneg_left le pos.le).trans (good v)

def gain (κ : ℝ) := Real.log (1+κ) / Real.log 2

theorem gain_pos (pos : 0 < κ) : 0 < gain κ :=
  div_pos (Real.log_pos (lt_add_of_pos_right _ pos)) log_two_pos

theorem score_bound (hp : p.Positive) (ne : u ≠ v) (pos : 0 < κ) (ends : block b a x = u)
    (good : p.good a κ (block 0 b x)) :
    gain κ ≤ score p.law univ (words A (b+a)) (label u v b) x := by
  have live : 0 < p.law.real ((words A (b+a)).atPoint x) := p.cylinder_pos hp _
  have price := Real.log_le_log (mul_pos (by positivity) live)
    (merged_mass p ne pos ends good)
  rw [Real.log_mul (by positivity) live.ne'] at price
  rw [score,pointCost,pointCost,univ_inter,univ_inter]
  change _ ≤ bits (p.law.real ((label u v b).atPoint x ∩ (words A (b+a)).atPoint x)) - _
  rw [inter_eq_right.mpr (forget u v b x),gain,bits,bits,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [price]) log_two_pos.le

end CutOverlaps.PairReader
