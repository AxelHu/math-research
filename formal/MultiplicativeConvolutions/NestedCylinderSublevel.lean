import MultiplicativeConvolutions.PartitionSublevelIteration

/-! Assemble cellwise finite-prefix exclusions across successive
partitions. Refinement ensures that the retained portion remains a
union of actual cells; consequently the uniform conditional-loss
estimate can be re-applied at every stage. -/
noncomputable section
namespace MultiplicativeConvolutions.NestedCylinderSublevel
open Set Finset MeasureTheory
open MultiplicativeConvolutions.PartitionSublevelIteration

variable {X : Type*} {I : ℕ→Type*}

def retained (J : ∀ n,Finset (I n)) (G : ∀ n,I n→Set X) : ℕ→Set X
  | 0 => Set.univ
  | n+1 => retained J G n \ (⋃ i∈J n,G n i)

theorem retained_cell_constancy
    (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    (hCover : ∀ n x,∃ j∈J n,x∈C n j)
    (hRefine : ∀ n i,i∈J (n+1) → ∀ x∈C (n+1) i,∀ y∈C (n+1) i,
      ∀ j∈J n,(x∈C n j ↔ y∈C n j) ∧ (x∈G n j ↔ y∈G n j)) :
    ∀ n i,i∈J n → ∀ x∈C n i,∀ y∈C n i,x∈retained J G n ↔ y∈retained J G n := by
  intro n
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    intro i hi x hx y hy
    obtain ⟨j,hj,hxj⟩ := hCover n x
    have hyj := ((hRefine n i hi x hx y hy j hj).1).mp hxj
    have he : x∈(⋃ j∈J n,G n j) ↔ y∈(⋃ j∈J n,G n j) := by
      simp only [mem_iUnion]
      exact exists_congr fun k=>exists_congr fun hk=>(hRefine n i hi x hx y hy k hk).2
    change (x∈retained J G n ∧ x∉(⋃ j∈J n,G n j)) ↔
      (y∈retained J G n ∧ y∉(⋃ j∈J n,G n j))
    rw [ih j hj x hxj y hyj,he]

def retainedKeys (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X) (n : ℕ) : Finset (I n) := by
  classical
  exact (J n).filter fun j=>(C n j∩retained J G n).Nonempty

theorem retained_as_actual_cells (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    (hCover : ∀ n x,∃ j∈J n,x∈C n j)
    (hRefine : ∀ n i,i∈J (n+1) → ∀ x∈C (n+1) i,∀ y∈C (n+1) i,
      ∀ j∈J n,(x∈C n j ↔ y∈C n j) ∧ (x∈G n j ↔ y∈G n j))
    (n : ℕ) :
    retained J G n=⋃ j∈retainedKeys J C G n,C n j := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hxj⟩ := hCover n x
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hj,⟨x,hxj,hx⟩⟩,hxj⟩⟩
  · intro hx
    obtain ⟨j,h⟩ := mem_iUnion.mp hx
    obtain ⟨hjR,hxj⟩ := mem_iUnion.mp h
    obtain ⟨hj,⟨y,hyj,hy⟩⟩ := Finset.mem_filter.mp hjR
    exact (retained_cell_constancy J C G hCover hRefine n j hj y hyj x hxj).mp hy

theorem retained_succ_actual (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    (hSub : ∀ n j,j∈J n → G n j⊆C n j) (n : ℕ) :
    retained J G (n+1)=retained J G n \ (⋃ j∈retainedKeys J C G n,G n j) := by
  classical
  ext x
  change (x∈retained J G n ∧ x∉(⋃ j∈J n,G n j)) ↔
    (x∈retained J G n ∧ x∉(⋃ j∈retainedKeys J C G n,G n j))
  constructor
  · intro h
    refine ⟨h.1,fun H=>h.2 ?_⟩
    obtain ⟨j,Hj⟩ := mem_iUnion.mp H
    obtain ⟨hj,hx⟩ := mem_iUnion.mp Hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨(Finset.mem_filter.mp hj).1,hx⟩⟩
  · intro h
    refine ⟨h.1,fun H=>h.2 ?_⟩
    obtain ⟨j,Hj⟩ := mem_iUnion.mp H
    obtain ⟨hj,hx⟩ := mem_iUnion.mp Hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hj,⟨x,hSub n j hj hx,h.1⟩⟩,hx⟩⟩

variable [MeasurableSpace X]

theorem power_bound_from_nested_cells (μ : Measure X) [IsFiniteMeasure μ]
    (f : X→ℝ) (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    {c q p B : ℝ} (hq0 : 0<q) (hq1 : q<1) (hp0 : 0<p) (hp1 : p<1) (hc : 0<c) (hB : 0<B)
    (hMass0 : μ.real Set.univ≤B)
    (hCover : ∀ n x,∃ j∈J n,x∈C n j)
    (hDisj : ∀ n,Set.PairwiseDisjoint (J n:Set (I n)) (C n))
    (hC : ∀ n j,j∈J n → MeasurableSet (C n j))
    (hG : ∀ n j,j∈J n → MeasurableSet (G n j))
    (hSub : ∀ n j,j∈J n → G n j⊆C n j)
    (hMass : ∀ n j,j∈J n → p*μ.real (C n j)≤μ.real (G n j))
    (hLarge : ∀ n j,j∈J n → ∀ x∈G n j,c*q^n≤|f x|)
    (hRefine : ∀ n i,i∈J (n+1) → ∀ x∈C (n+1) i,∀ y∈C (n+1) i,
      ∀ j∈J n,(x∈C n j ↔ y∈C n j) ∧ (x∈G n j ↔ y∈G n j)) :
    ∃ a M : ℝ,0<a ∧ 0<M ∧ ∀ u,0<u → u<c → μ.real {x | |f x|≤u}≤M*u^a := by
  classical
  let R := retainedKeys J C G
  have hR (n : ℕ) (j : I n) (hj : j∈R n) : j∈J n := (Finset.mem_filter.mp hj).1
  have H := power_bound_of_partition_witnesses μ f Set.univ (retained J G) R C G
    hq0 hq1 hp0 hp1 hc hB hMass0 (by rw [retained])
    (retained_as_actual_cells J C G hCover hRefine)
    (fun n i hi j hj hij=>hDisj n (hR n i hi) (hR n j hj) hij)
    (fun n j hj=>hC n j (hR n j hj)) (fun n j hj=>hG n j (hR n j hj))
    (fun n j hj=>hSub n j (hR n j hj)) (fun n j hj=>hMass n j (hR n j hj))
    (retained_succ_actual J C G hSub) (fun n j hj=>hLarge n j (hR n j hj))
  simpa only [Set.mem_univ,true_and] using H


end MultiplicativeConvolutions.NestedCylinderSublevel
