import Mathlib.Topology.Algebra.InfiniteSum.Real
import JointCap.MomentStep

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C : ℝ} {ι : Type*}

variable [BorelSpace V] [IsProbabilityMeasure μ]

/-- The inductive bound grows neither with time nor with the number of tubes. -/
theorem all_layers (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ ≤ 1) (hC : exp ((q - 1) * (v * T)) ≤ C)
    (n : ℕ) : UniformBound ι μ K X η T q v ρ C (T + n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    intro P _ s A hd ht _
    exact (Part.terminal hq hv hd ht).trans hC
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact layer_step blocks hX hμ hη hq hv hρ hC ih

theorem finite_layers (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ ≤ 1) (hC : exp ((q - 1) * (v * T)) ≤ C)
    (hP : P ∈ K) {s : Finset ι} {A : ι → Part X P η}
    (hd : Set.PairwiseDisjoint (↑s) (fun j => (A j).piece))
    (hl : LayerCondition s A T q v ρ C) :
    ∑ j ∈ s, (A j).moment μ q v ≤ C := by
  obtain ⟨u, hu⟩ := (s.finite_toSet.image (fun j => (A j).time)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (u - T)
  apply all_layers blocks hX hμ hη hq hv hρ hC n P hP s A hd _ hl
  intro i hi
  exact (hu (Set.mem_image_of_mem (fun j => (A j).time) hi)).trans (by linarith)

theorem mixed_radius_moment (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hP : P ∈ K) {s : Finset ι} {A : ι → Part X P η}
    (hd : Set.PairwiseDisjoint (↑s) (fun j => (A j).piece)) :
    ∑ j ∈ s, (A j).moment μ q v ≤ exp ((q - 1) * (v * T)) / (1 - ρ) := by
  have hpos := sub_pos.mpr hρ
  apply finite_layers blocks hX hμ hη hq hv hρ.le _ hP hd
  · left
    apply le_of_eq
    have he := div_mul_cancel₀ (exp ((q - 1) * (v * T))) hpos.ne'
    linarith only [he]
  · exact (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (exp_pos _).le
      (sub_le_self _ hρ₀))

/-- At equal radii a nonexpanding moment is enough. -/
theorem same_radius_moment (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ : ρ ≤ 1)
    (hP : P ∈ K) {s : Finset ι} {A : ι → Part X P η}
    (hd : Set.PairwiseDisjoint (↑s) (fun j => (A j).piece))
    (ht : Part.sameTime s A) :
    ∑ j ∈ s, (A j).moment μ q v ≤ exp ((q - 1) * (v * T)) :=
  finite_layers blocks hX hμ hη hq hv hρ le_rfl hP hd (Or.inr ht)

theorem mixed_radius_series (blocks : ∀ P ∈ K, Nonempty (Block μ K X P η T q v ρ))
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hP : P ∈ K) {A : ι → Part X P η}
    (hd : Pairwise fun i j => Disjoint (A i).piece (A j).piece) :
    Summable (fun i => (A i).moment μ q v) ∧
    ∑' i, (A i).moment μ q v ≤ exp ((q - 1) * (v * T)) / (1 - ρ) := by
  have hf : 0 ≤ (fun i => (A i).moment μ q v) := fun i => (A i).moment_nonneg
  have hfin (s : Finset ι) : ∑ j ∈ s, (A j).moment μ q v ≤
      exp ((q - 1) * (v * T)) / (1 - ρ) :=
    mixed_radius_moment blocks hX hμ hη hq hv hρ₀ hρ hP
      (fun _ _ _ _ hij => hd hij)
  exact ⟨summable_of_sum_le hf hfin, Real.tsum_le_of_sum_le hf hfin⟩

end JointCap
