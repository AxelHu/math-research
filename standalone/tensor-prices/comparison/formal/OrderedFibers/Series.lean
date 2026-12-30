module

public import OrderedFibers.Results
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Infinite sequences with coincident answer tuples

A single zero coordinate already forces the joint correlations to
vanish eventually. If all coordinates are positive, divergence of
the sum of the individual gaps is necessary and sufficient.
-/

noncomputable section
open Filter
open scoped Topology
namespace OrderedPhases.Power.Fibers

theorem products_zero {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ 1) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, v i) atTop (𝓝 0) ↔
      (∃ i, v i = 0) ∨ ¬ Summable (fun i => 1-v i) := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hp,hs⟩ := hn
    have hl : Summable (fun i => Real.log (v i)) := by
      have h' : Summable (fun i => v i - 1) := by
        simpa only [neg_sub] using hs.neg
      simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable h'
    have he := Real.hasProd_of_hasSum_log (fun i => lt_of_le_of_ne (hv i) (hp i).symm) hl.hasSum
    exact (Real.exp_pos _).ne (tendsto_nhds_unique h he.tendsto_prod_nat)
  rintro (⟨i, hi⟩ | hn)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hn) hi).symm
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sub_nonneg.mpr (hu i))).mp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd)
    (fun _ => Finset.prod_nonneg (fun i _ => hv i)) ?_
  intro n
  change _ ≤ Real.exp (-(∑ i ∈ Finset.range n, (1-v i)))
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => hv i)
    (fun i _ => by linarith [Real.add_one_le_exp (-(1-v i))])

variable {X J D : Type} [Fintype X] [Fintype J] {L : J → X → D}
  (μ : ℕ → Law X) (q : ℕ → X → Circle)

def initial (L : J → X → D) (μ : ℕ → Law X) (q : ℕ → X → Circle) (n : ℕ) :=
  joint L (fun i : Fin n => μ i) (fun i : Fin n => q i)

theorem series_of_uniform {τ : ℝ} (hu : Uniform L τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    Tendsto (initial L μ q) atTop (𝓝 0) ↔
      (∃ i, value L (μ i) (q i) = 0) ∨
        ¬ Summable (fun i => 1-value L (μ i) (q i)) := by
  let v := fun i => value L (μ i) (q i)
  let P := fun n => ∏ i ∈ Finset.range n, v i
  have hv (i : ℕ) : 0 ≤ v i := value_nonneg _ _ _
  have hp (n : ℕ) : 0 ≤ P n := Finset.prod_nonneg (fun i _ => hv i)
  obtain ⟨θ, hθ, _, h⟩ := hu
  have hb (n : ℕ) : P n ≤ initial L μ q n ∧ initial L μ q n ≤ (P n)^θ := by
    have he := h (Fin n) (fun i => μ i) (fun i => q i) (fun i => hm i)
    unfold P
    rw [← Fin.prod_univ_eq_prod_range v n]
    exact he
  rw [← products_zero hv (fun i => value_le _ _ _)]
  constructor
  · intro hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl hp
      (fun n => (hb n).1)
  intro hl
  have ht := ((Real.continuous_rpow_const hθ.le).tendsto 0).comp hl
  rw [Real.zero_rpow hθ.ne'] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => value_nonneg _ _ _) (fun n => (hb n).2)

theorem series [DecidableEq X] [DecidableEq D] (hl : Lifts L)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    Tendsto (initial L μ q) atTop (𝓝 0) ↔
      (∃ i, value L (μ i) (q i) = 0) ∨
        ¬ Summable (fun i => 1-value L (μ i) (q i)) :=
  series_of_uniform μ q (uniform_any hl ht) hm

end OrderedPhases.Power.Fibers
