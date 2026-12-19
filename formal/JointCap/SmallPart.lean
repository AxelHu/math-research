import JointCap.ReverseHolder
import JointCap.SmallBlocks

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

namespace Part

variable {P : V →L[ℝ] Y} {a : Family V}

theorem charge_reverse (A : Part X P η) (hX : ∀ᵐ x ∂μ, x ∈ X)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (h₀ : 0 ≤ q) (hq : q < 1)
    {c : a.I → ℝ} (hc : ∀ i, 0 < c i)
    (hS : ∑ i ∈ Finset.univ.filter
        (Hit a X A.readout A.center (exp (-A.time))), c i ≤ 1) :
    ∑ i, a.p i * exp ((q - 1) * log (a.p i / c i)) *
        positivePower q (μ.real (A.pre a i)) ≤ positivePower q (μ.real A.piece) := by
  let S := Finset.univ.filter (Hit a X A.readout A.center (exp (-A.time)))
  have inactive (i : a.I) (hi : i ∉ S) : A.pre a i = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx.1, A.inside hx.2⟩)
  have hsum : μ.real A.piece = ∑ i ∈ S, a.p i * μ.real (A.pre a i) := by
    rw [ha.law _ A.measurable]
    simp_rw [← A.measure_pre hX]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp [inactive i hi]
  have h := charge_holder_reverse h₀ hq (fun i (_ : i ∈ S) => hp i) (fun i _ => hc i)
    (fun i _ => measureReal_nonneg (μ := μ) (s := A.pre a i)) hsum hS
  refine le_trans (le_of_eq ?_) h
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  simp [inactive i hi, positivePower]

variable [BorelSpace V] [IsProbabilityMeasure μ]

/-- Every positive branch sees a full partition when the parent sees one,
including in the presence of exact overlaps and singular linear parts. -/
theorem pre_total {ι : Type*} (s : Finset ι) (A : ι → Part X P η)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hX : MeasurableSet X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hd : Set.PairwiseDisjoint (↑s) (fun j => (A j).piece))
    (hs : ∑ j ∈ s, μ.real (A j).piece = 1) (i : a.I) :
    ∑ j ∈ s, μ.real ((A j).pre a i) = 1 := by
  let z := fun k : a.I => ∑ j ∈ s, μ.real ((A j).pre a k)
  have hu (k : a.I) : z k ≤ 1 := by
    have hdis : Set.PairwiseDisjoint (↑s) (fun j => (A j).pre a k) :=
      fun _ hj _ hl hne => pre_disjoint (hd hj hl hne) k
    exact (sum_measureReal_le_measureReal_univ (μ := μ)
      (fun j _ => hX.inter ((A j).measurable.preimage (a.measurable_atPoint k)))
      hdis).trans_eq probReal_univ
  have he : ∑ k, a.p k * z k = 1 := by
    unfold z
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← hs]
    apply Finset.sum_congr rfl
    intro j _
    rw [ha.law _ (A j).measurable]
    simp_rw [(A j).measure_pre hμ]
  have hz : ∑ k, a.p k * (1 - z k) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ha.total, he, sub_self]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (hp k).le (sub_nonneg.mpr (hu k))).mp hz i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hp i).ne')).symm

end Part

end JointCap
