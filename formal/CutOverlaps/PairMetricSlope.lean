import CutOverlaps.PairMetricHistory

/-! Information in a finite metric grid above and below the almost
sure scale. The two-sided cut estimates are unchanged. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Phase

open Components Cells Information Angles
variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}

namespace ScaleData

variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

def fee (s : Presentation f I) (p : Process A) (L : ℕ) :=
  score p.law univ (s.coding.cell 0 L) (trivialCells A)

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] [Nonempty A] in
theorem fee_identity (s : Presentation f I) (p : Process A) (n L : ℕ) (x : Path A) :
    fee s p L x = information p n x - bill p (s.coding.cell 0 L) n x +
      score p.law univ (s.coding.cell 0 L) (words A n) x := by
  rw [←word_score,fee,bill]
  simp only [score,pair_trivial,Cells.pair_comm (words A n)]
  ring

theorem fine_slope {L : ℕ → ℕ} {a t : ℝ} (above : d.χ < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n) (lt : t < d.projected) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*t ≤ fee s p (L n) x := by
  let ε := (d.projected-t)/2
  have he : 0 < ε := half_pos (sub_pos.mpr lt)
  have low := source_lower p (sub_lt_self (sourceRate p) he)
  have up := d.conditional_upper above fine (lt_add_of_pos_right _ he)
  have eq : d.projected = sourceRate p - hiddenRate p (s.observed d.meas) :=
    (s.history_identity d.meas d.inj p).symm
  filter_upwards [low,up,ae_all_iff.mpr (fun n =>
    score_nonnegative p.law (s.coding.cell 0 (L n)) (words A n))] with x hl hu nn
  filter_upwards [hl,hu] with n hn hm
  rw [fee_identity s p n]
  have e := congrArg ((n:ℝ) * ·) eq
  unfold ε at hn hm
  linarith only [hn,hm,nn n,e]

theorem coarse_slope {L : ℕ → ℕ} {a t : ℝ} (below : a < d.χ)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a) (gt : d.projected < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, fee s p (L n) x ≤ n*t := by
  let ε := (t-d.projected)/3
  have he : 0 < ε := div_pos (sub_pos.mpr gt) (by norm_num)
  have high := source_upper p (lt_add_of_pos_right (sourceRate p) he)
  have low := d.conditional_lower L (sub_lt_self _ he)
  have eq : d.projected = sourceRate p - hiddenRate p (s.observed d.meas) :=
    (s.history_identity d.meas d.inj p).symm
  filter_upwards [high,low,d.rows below coarse he] with x hh hl hr
  filter_upwards [hh,hl,hr] with n hn hm hc
  rw [fee_identity s p n]
  have e := congrArg ((n:ℝ) * ·) eq
  unfold ε at hn hm hc
  linarith only [hn,hm,hc,e]


end ScaleData
end CutOverlaps.Phase
