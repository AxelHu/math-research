import JointCap.TubeMixture
import JointCap.TubePull

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical
variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C L : ℝ}

variable [BorelSpace V] {u t : ℝ} {F : V → Y}

/-- The hitting set is formed for the smaller tube. Only after taking
its total charge do we compare the original masses of the enlarged tube. -/
theorem Block.tube_step (B : Block μ K X P η T q v ρ)
    (hb : 1 ≤ blockMoment B.family B.costs q v)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hη : 0 ≤ η) (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C)
    (m : B.family.I → Measure V) (hp : ∀ i, IsProbabilityMeasure (m i))
    (hs : ∀ i, ∀ᵐ x ∂m i, x ∈ X)
    (hn : ∀ i, TubeUntil μ (m i) X (P.comp (B.family.U i)) η q v C L u)
    (hf : Near X P F η) (y : Y) (ht : T ≤ t) (ht' : t ≤ u + 1) :
    (B.mixture m).real (Tube X F y (exp (-t))) ≤
      C * (μ.real (Tube X F y (L * exp (-t)))) ^ q *
        (exp (-t)) ^ ((1 - q) * v) := by
  let S := Finset.univ.filter (Hit B.family X F y (exp (-t)))
  let x := fun i => μ.real (B.family.atPoint i ⁻¹' Tube X F y (L * exp (-t)))
  let z := fun i => (m i).real (B.family.atPoint i ⁻¹' Tube X F y (exp (-t)))
  let r := exp (-t) ^ ((1 - q) * v)
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos (exp_pos _) _).le
  have hsum : ∑ i ∈ S, B.family.p i * x i ≤ μ.real (Tube X F y (L * exp (-t))) := by
    rw [B.valid.law _ (hf.compact_tube hX _ _).measurableSet]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
      mul_nonneg (B.positive i).le measureReal_nonneg
  have he := hit_power hq hq' (fun i (_ : i ∈ S) => B.positive i)
    (fun i _ => B.cost_pos i) (fun i _ => measureReal_nonneg (μ := μ)
      (s := B.family.atPoint i ⁻¹' Tube X F y (L * exp (-t)))) hsum
    (B.capacity F y _ hf (exp_le_exp.mpr (neg_le_neg ht)))
  rw [B.mixture_real hb m hp (hf.compact_tube hX _ _).measurableSet]
  calc
    _ = ∑ i ∈ S, B.tilted i * z i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hh : ¬ Hit B.family X F y (exp (-t)) i :=
        fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      unfold z
      rw [miss_zero (hs i) i hh, mul_zero]
    _ ≤ ∑ i ∈ S, C * (B.family.p i * exp ((q - 1) * log (B.family.p i / B.costs i)) *
          x i ^ q) * r := by
      apply Finset.sum_le_sum
      intro i _
      have htime : t - B.family.duration i ≤ u := by linarith only [ht', (B.duration i).1]
      have hpre := (hn i).preimage i hμ (hs i) B.preserves (B.valid.contract i)
        hη hf y htime
      apply le_trans (mul_le_mul_of_nonneg_right (B.tilted_le hb i) (show 0 ≤ z i from
        measureReal_nonneg))
      exact (mul_le_mul_of_nonneg_left hpre (B.factor_pos i).le).trans_eq
        (factor_exp_time B.family B.costs q v C t (x i) i)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) hr

end JointCap
