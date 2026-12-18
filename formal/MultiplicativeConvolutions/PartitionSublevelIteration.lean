import MultiplicativeConvolutions.GeometricSublevelIteration
import Mathlib.MeasureTheory.Measure.Real

/-! Sum a per-cylinder positive-mass exclusion over finite disjoint
partitions. Then iterate the exclusions at decreasing geometric
thresholds to get the power bound for the actual sublevel sets. -/
noncomputable section
namespace MultiplicativeConvolutions.PartitionSublevelIteration
open Set MeasureTheory Finset
open MultiplicativeConvolutions.GeometricSublevelIteration

variable {X I : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem partition_loss (J : Finset I) {A : Set X} (C G : I→Set X)
    (hCover : A=⋃ j∈J,C j) (hDisj : Set.PairwiseDisjoint (J:Set I) C)
    (hC : ∀ j∈J,MeasurableSet (C j)) (hG : ∀ j∈J,MeasurableSet (G j))
    (hSub : ∀ j∈J,G j⊆C j) {p : ℝ}
    (hMass : ∀ j∈J,p*μ.real (C j)≤μ.real (G j)) :
    μ.real (A\(⋃ j∈J,G j))≤(1-p)*μ.real A := by
  have hGsub : (⋃ j∈J,G j)⊆A := by
    rw [hCover]
    exact Set.iUnion₂_mono hSub
  have hGmeas : MeasurableSet (⋃ j∈J,G j) := MeasurableSet.biUnion J.countable_toSet hG
  have hGdisj : Set.PairwiseDisjoint (J:Set I) G := by
    intro i hi j hj hij
    exact (hDisj hi hj hij).mono (hSub i hi) (hSub j hj)
  have hL : p*μ.real A≤μ.real (⋃ j∈J,G j) := by
    rw [hCover,measureReal_biUnion_finset hDisj hC,measureReal_biUnion_finset hGdisj hG,Finset.mul_sum]
    exact Finset.sum_le_sum hMass
  rw [measureReal_diff hGsub hGmeas]
  linarith

theorem power_bound_of_partition_witnesses {I : ℕ→Type*}
    (f : X→ℝ) (K : Set X) (A : ℕ→Set X) (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    {c q p B : ℝ} (hq0 : 0<q) (hq1 : q<1) (hp0 : 0<p) (hp1 : p<1) (hc : 0<c) (hB : 0<B)
    (h0 : μ.real (A 0)≤B) (hK : K⊆A 0)
    (hCover : ∀ n,A n=⋃ j∈J n,C n j)
    (hDisj : ∀ n,Set.PairwiseDisjoint (J n:Set (I n)) (C n))
    (hC : ∀ n j,j∈J n → MeasurableSet (C n j))
    (hG : ∀ n j,j∈J n → MeasurableSet (G n j))
    (hSub : ∀ n j,j∈J n → G n j⊆C n j)
    (hMass : ∀ n j,j∈J n → p*μ.real (C n j)≤μ.real (G n j))
    (hNext : ∀ n,A (n+1)=A n\(⋃ j∈J n,G n j))
    (hLarge : ∀ n j,j∈J n → ∀ x∈G n j,c*q^n≤|f x|) :
    ∃ a M : ℝ,0<a ∧ 0<M ∧ ∀ u,0<u → u<c → μ.real {x∈K | |f x|≤u}≤M*u^a := by
  have hStep (n : ℕ) : μ.real (A (n+1))≤(1-p)*μ.real (A n) := by
    rw [hNext]
    exact partition_loss μ (J n) (C n) (G n) (hCover n) (hDisj n) (hC n) (hG n) (hSub n) (hMass n)
  have hRetain (n : ℕ) (u : ℝ) (hu : 0<u) (hnu : u<c*q^n) :
      {x∈K | |f x|≤u}⊆A n := by
    induction n with
    | zero => exact fun x hx=>hK hx.1
    | succ n ih =>
      have hDecrease : c*q^(n+1)≤c*q^n := by
        rw [pow_succ,←mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hq1.le
      have hu' := hnu.trans_le hDecrease
      intro x hx
      rw [hNext]
      refine ⟨ih hu' hx,fun H=>?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp H
      obtain ⟨hjJ,hjG⟩ := mem_iUnion.mp hj
      exact (not_le_of_gt hu') ((hLarge n j hjJ x hjG).trans hx.2)
  exact measure_sublevel_bound μ f K A hq0 hq1 (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
    hc hB h0 hStep hRetain


end MultiplicativeConvolutions.PartitionSublevelIteration
