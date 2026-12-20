import LinearRate.TwoScalarTime

/-! Exact upper bounds at every positive time. The same initial
two-point law simultaneously maximizes crossing probability and
remaining tail, and equality in just one bound identifies it. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem full_pair_persists (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hp : fullPair μ) (n : ℕ) : extremal (op.iterate μ n) D := by
  induction n with
  | zero => exact ((full_pair_iff μ D op hd h).mp hp).2
  | succ n ih =>
    rw [op.iterate_succ]
    exact extremal_forward _ D op hd h ih

theorem radius_envelope (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {n : ℕ} (hn : 1 ≤ n) :
    radius (op.iterate μ n) ≤ 2 * halfOrbit n ∧
      (radius (op.iterate μ n) = 2 * halfOrbit n ↔ fullPair μ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 2 * halfOrbit 1 = 1/2 by norm_num [halfOrbit]]
    exact radius_first μ D op hd h
  | succ n _ ih =>
    obtain ⟨hl,he⟩ := radius_step (op.iterate μ n) D op hd h
    rw [op.iterate_succ, halfOrbit_step]
    rcases ih.1.eq_or_lt with htop | hbelow
    · have hp := ih.2.mp htop
      have hab := he.mpr (full_pair_persists μ D op hd h hp n)
      rw [htop] at hab
      exact ⟨hab.le,iff_of_true hab hp⟩
    have hu : 2 * halfOrbit n ≤ 1 := by linarith only [(halfOrbit_bounds n).2]
    have hs := hl.trans_lt (advance_strict hbelow hu)
    exact ⟨hs.le,iff_of_false hs.ne (fun hp => hbelow.ne (ih.2.mpr hp))⟩

theorem crossing_envelope (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {n : ℕ} (hn : 1 ≤ n) :
    op.crossingProbability μ n ≤ 2 * (halfOrbit n)^2 ∧
      (op.crossingProbability μ n = 2 * (halfOrbit n)^2 ↔ fullPair μ) := by
  have hb := radius_envelope μ D op hd h hn
  have he : radius (op.iterate μ n)^2 = 2 * op.crossingProbability μ n := radius_sq _
  have hp := radius_nonneg (op.iterate μ n)
  have hu := pow_le_pow_left₀ hp hb.1 2
  refine ⟨by linarith only [he,hu], ?_⟩
  rw [← hb.2]
  constructor
  · intro ht
    have hz : (radius (op.iterate μ n) - 2 * halfOrbit n) *
        (radius (op.iterate μ n) + 2 * halfOrbit n) = 0 := by
      linarith only [he,ht]
    have hh : 0 < radius (op.iterate μ n) + 2 * halfOrbit n := by
      linarith only [hp,(halfOrbit_bounds n).1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hh.ne')
  intro ht
  rw [ht] at he
  linarith only [he]

theorem tail_envelope (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {n : ℕ} (hn : 1 ≤ n) :
    op.remaining μ n ≤ 2 * halfOrbit n ∧
      (op.remaining μ n = 2 * halfOrbit n ↔ fullPair μ) := by
  obtain ⟨hu,he⟩ := radius_envelope μ D op hd h hn
  have hl : op.remaining μ n ≤ radius (op.iterate μ n) := sharp_tail op μ D hd h n
  refine ⟨hl.trans hu,?_,?_⟩
  · intro hh
    exact he.mp (le_antisymm hu (hh.ge.trans hl))
  intro hp
  exact ((sharp_time_equality μ D op hd h n).2.mpr
    (full_pair_persists μ D op hd h hp n)).trans (he.mpr hp)

end LinearRate.RankTwo
