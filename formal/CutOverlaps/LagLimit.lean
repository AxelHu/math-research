import CutOverlaps.LagBatch

/-! Sparse random sets of levels capture sublinear mass
at a uniform test start. The indexing filter is arbitrary.
Neither the word lengths nor the number of blocks have
to vary regularly. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

universe u

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    {p : Process A} {τ : A → ℝ}

theorem quantitative (p : Process A) (positive : ∀ a, 0 < τ a)
    {ε : ℝ} (fee : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {X : Type u} [MeasurableSpace X], ∀ s : Batch p X,
      s.amount / s.length ≤ η → s.mean τ / s.n ≤ ε := by
  obtain ⟨K,scale⟩ := pace positive
  obtain ⟨η,pos,h⟩ := sparse p (by norm_num : (0:ℝ) < 8) fee K
  refine ⟨η,pos,?_⟩
  intro X inst s cheap
  have budget := (div_le_iff₀ s.length_positive).mp cheap
  have bound := h s.width s.size.le s.profile scale (Draws.plan s.width s.m) s.data budget
  rw [Batch.mean,show s.reward τ / s.m / s.n = s.reward τ / ((s.m:ℝ)*s.n) by ring]
  exact (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr s.tests) (Nat.cast_pos.mpr s.width))).mpr bound

theorem delay {ι : Type*} {l : Filter ι} {X : ι → Type u} [∀ i, MeasurableSpace (X i)]
    (positive : ∀ a, 0 < τ a) (s : ∀ i, Batch p (X i))
    (small : Tendsto (fun i => (s i).amount / (s i).length) l (𝓝 0)) :
    Tendsto (fun i => (s i).mean τ / (s i).n) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pos
  obtain ⟨η,fee,h⟩ := quantitative p positive (half_pos pos)
  filter_upwards [small.eventually (gt_mem_nhds fee)] with i cheap
  have nn := div_nonneg ((s i).nonneg τ) (show 0 ≤ ((s i).n:ℝ) from Nat.cast_nonneg _)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg nn]
  exact (h (s i) (le_of_lt cheap)).trans_lt (half_lt_self pos)

end CutOverlaps.Lags
