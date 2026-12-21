import CutOverlaps.FirstGaps

/-! Recover both labels on the reindexed grid. Only the first
and third sampled levels require estimates on boundary strips.
Their probabilities are uniform over all choices of fine grid. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Grid Phase

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {p : Process A} {g : Coding A I}
    {θ C : ℝ} {D n B q i : ℕ} {a : Schedule n B q}

def recovery (d : g.Distortion D) (good : g.Good p.law θ)
    (fits : Fits a D C) (large : 2*Fintype.card I ≤ C)
    (size : (i:ℝ) ≤ C*n) :
    Recovery (a.scales (g.scales θ)) p n i (count I) C := by
  have left : g.precision ((words A i).pair (g.cell θ (B*n))) i (radius (2^a.l)) := by
    intro x y h j
    have raw := Coding.within_of_cell (g := g) (θ := θ) (k := B*n) (x := x) (y := y) h.2
    exact (d.backward i x y _ h.1 (period_pos _).le raw j).trans (fits i size).1
  have right : g.precision ((words A i).pair (Grid.moved (g.cell θ (2 * 2^q)) i)) 0
      (radius (2^q)) := by
    intro x y h j
    have raw := Coding.within_of_cell (g := g) (θ := θ) (k := 2 * 2^q)
      (x := shift i x) (y := shift i y) h.2
    rw [Coding.shift_zero,Coding.shift_zero]
    exact (d.forward i x y _ h.1 (period_pos _).le raw j).trans (fits i size).2
  refine {
    input := shift i ⁻¹' edge g.value (2^a.l) θ (radius (2^a.l))
    output := shift ((0:ℕ):ℤ) ⁻¹' edge g.value (2^q) θ (radius (2^q))
    small := ?_
    inputList := ?_
    outputList := ?_
    backward := ?_
    forward := ?_ }
  · refine le_trans ?_ (div_le_div_of_nonneg_right large (by positivity : 0 ≤ (n:ℝ)+1))
    rw [two_mul,add_div]
    have h := a.big
    have t := a.later
    exact add_le_add (good.mass i rfl a.two a.growth)
      (good.mass 0 rfl (by omega : 2 ≤ q) ((Nat.succ_le_succ t).trans q.lt_two_pow_self))
  · rw [a.at_low,a.at_mid]
    exact g.safe_lists θ left
  · rw [a.at_fine,a.at_high]
    have h := g.safe_lists θ right
    rw [Coding.moved_zero] at h
    exact h
  · rw [a.at_low,a.at_mid]
    exact g.safe_read θ left
  rw [a.at_fine,a.at_high]
  have h := g.safe_read θ right
  rw [Coding.moved_zero] at h
  exact h

end CutOverlaps.First
