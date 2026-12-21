import CutOverlaps.GridSample

/-! The exact word floor also controls every retained word
inside a fixed continuation. No lower bound for the mass of
the continuation itself is needed. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid.Selection

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    (a : Selection e j b N β) {x : Path A}

abbrev WH := (words A b).pair a.H

theorem atom_lower (hx : x ∈ a.T) :
    wordFloor (Fintype.card A) N / 2 * a.sample.real (a.H.atPoint x) ≤
      a.sample.real (a.WH.atPoint x) := by
  let Q := experiment p b (ν j)
  let V := a.H.atPoint x
  let d := wordFloor (Fintype.card A) N
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have good : later b V := by
    refine continuation_later (m := a.m) ?_
    intro y hy
    change a.H.atPoint y ⊆ a.H.atPoint x
    rw [a.H.stable hy]
  have eq : Q.real (a.WH.atPoint x) = Q.real V * wordProb p (block 0 b x) := by
    change Q.real (wordEvent (block 0 b x) ∩ V) = _
    rw [inter_comm,wordProb,←experiment_mass p b (ν j),measureReal_def,
      independent_tail _ good (a.H.meas x),ENNReal.toReal_mul]
    rfl
  have low : d * Q.real V ≤ Q.real (a.WH.atPoint x) := by
    rw [eq,mul_comm]
    exact mul_le_mul_of_nonneg_left (e.retained j b N hx.1).2 measureReal_nonneg
  have keep : (1/2) * Q.real (a.WH.atPoint x) ≤ Q.real (a.T ∩ a.WH.atPoint x) :=
    (mul_le_mul_of_nonneg_right (by linarith only [a.cap]) measureReal_nonneg).trans
      (a.regularity.pair hx)
  have le : d * Q.real (a.T ∩ V) ≤ Q.real (a.WH.atPoint x) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) hd).trans low
  unfold sample
  rw [conditional_real _ a.measurable,conditional_real _ a.measurable,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  change d/2 * Q.real (a.T ∩ V) ≤ Q.real (a.T ∩ a.WH.atPoint x)
  linarith only [keep,le]

variable {S : Type*} [MeasurableSpace S] (σ : Measure S) [IsProbabilityMeasure σ]

theorem relative_floor (hx : x ∈ a.T) {L R : Set (Path A × S)}
    (low : Prod.fst ⁻¹' a.WH.atPoint x ⊆ L)
    (high : R ⊆ Prod.fst ⁻¹' a.H.atPoint x) :
    wordFloor (Fintype.card A) N / 2 * (a.sample.prod σ).real R ≤
      (a.sample.prod σ).real L := by
  have h : 0 ≤ wordFloor (Fintype.card A) N / 2 :=
    div_nonneg (Real.exp_pos _).le (by norm_num)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono high) h).trans
    (le_trans ?_ (measureReal_mono low))
  rw [marginal,marginal]
  exact a.atom_lower hx

end CutOverlaps.Grid.Selection
