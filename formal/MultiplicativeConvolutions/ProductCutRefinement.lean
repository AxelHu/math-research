import MultiplicativeConvolutions.CoarseCutRefinement
import MultiplicativeConvolutions.CodedPolynomialExclusions

/-! The simultaneous product first cut is a measurable finite
partition. A later coarse partition refines both the earlier genuine
product cells and all bounded-fresh-prefix removal events inside them. -/
noncomputable section
namespace MultiplicativeConvolutions.ProductCutRefinement
open Set MeasureTheory Finset
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.CoarseCutRefinement
open MultiplicativeConvolutions.CodedPolynomialExclusions

variable {I : Type*} [Fintype I] {m : ℕ} [NeZero m]

abbrev JointKey (m : ℕ) (K : I→ℕ) := ∀ i,Key m (K i)

def jointStopCell {K : I→ℕ} (w : JointKey m K) : Set (I→ℕ→Fin m) :=
  Set.univ.pi (fun i=>cell (w i).2)

def jointGoodKeys (dur : I→Fin m→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤dur i j) (t : ℝ) (K : I→ℕ) : Finset (JointKey m K) := by
  classical
  exact Finset.univ.filter (fun w=>∀ i,w i∈goodKeys (dur i) ha (hA i) t (K i))

theorem joint_cut_partition (dur : I→Fin m→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤dur i j)
    {t : ℝ} {K : I→ℕ} (hK : ∀ i,t≤((K i):ℝ)*a) :
    (⋃ w∈jointGoodKeys dur ha hA t K,jointStopCell w)=Set.univ ∧
      Set.PairwiseDisjoint (jointGoodKeys dur ha hA t K : Set (JointKey m K))
        (fun w=>jointStopCell w) := by
  classical
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    have H (i : I) : ∃ w∈goodKeys (dur i) ha (hA i) t (K i),x i∈cell w.2 := by
      have h : x i∈⋃ w∈goodKeys (dur i) ha (hA i) t (K i),cell w.2 := by
        rw [(stopped_partition (dur i) ha (hA i) (hK i)).1]
        trivial
      simpa only [Set.mem_iUnion,exists_prop] using h
    choose w hw hx using H
    have hwJ : w∈jointGoodKeys dur ha hA t K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hwJ,fun i _=>hx i⟩⟩
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hne
    funext i
    have hvᵢ := (Finset.mem_filter.mp hv).2 i
    have hwᵢ := (Finset.mem_filter.mp hw).2 i
    by_contra! H
    have dis := (stopped_partition (dur i) ha (hA i) (hK i)).2 hvᵢ hwᵢ H
    exact (Set.disjoint_left.mp dis) (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i))

def jointKeyTail {K : I→ℕ} (w : JointKey m K) (x : I→ℕ→Fin m) (i : I) :
    ℕ→Fin m := keyTail (w i).1.1 (x i)

theorem late_cells_refine_product_masks
    (dur : I→Fin m→ℝ) {a b : ℝ} (ha : 0<a) (hA : ∀ i j,a≤dur i j)
    (hb : 0<b) (hB : ∀ i j,dur i j≤b)
    {t T : ℝ} (ht : 0≤t) {L : ℕ} (hT : t+b+(L:ℝ)*b≤T)
    {K K' : I→ℕ} {e : JointKey m K} {ℓ : JointKey m K'}
    (he : e∈jointGoodKeys dur ha hA t K) (hl : ℓ∈jointGoodKeys dur ha hA T K')
    {x y : I→ℕ→Fin m} (hx : x∈jointStopCell ℓ) (hy : y∈jointStopCell ℓ)
    (G : Finset (I→Fin L→Fin m)) :
    (x∈jointStopCell e ↔ y∈jointStopCell e) ∧
    (x∈jointStopCell e∩(jointKeyTail e ⁻¹' (⋃ w∈G,jointCell w)) ↔
      y∈jointStopCell e∩(jointKeyTail e ⁻¹' (⋃ w∈G,jointCell w))) := by
  have direction {u v : I→ℕ→Fin m} (hu : u∈jointStopCell ℓ) (hv : v∈jointStopCell ℓ)
      (heU : u∈jointStopCell e) :
      v∈jointStopCell e ∧ ∀ i k,k<L → jointKeyTail e u i k=jointKeyTail e v i k := by
    have H (i : I) : ∀ j<(e i).1.1+L,u i j=v i j := by
      have hLT := cell_cut_eq (dur i) ha (hA i) ((Finset.mem_filter.mp hl).2 i)
        (hu i (Set.mem_univ i))
      have hET := cell_cut_eq (dur i) ha (hA i) ((Finset.mem_filter.mp he).2 i)
        (heU i (Set.mem_univ i))
      have hAg : ∀ j<firstCut (dur i) ha (hA i) (u i) T,u i j=v i j := by
        rw [hLT]
        intro j hj
        exact ((mem_cell_iff _ _).mp (hu i (Set.mem_univ i)) ⟨j,hj⟩).trans
          ((mem_cell_iff _ _).mp (hv i (Set.mem_univ i)) ⟨j,hj⟩).symm
      rw [←hET]
      exact (late_prefix_refines_early_and_tail (dur i) ha (hA i) hb (hB i) ht hT hAg).2
    refine ⟨?_,fun i k hk=>H i _ (Nat.add_lt_add_left hk _)⟩
    intro i _
    apply (mem_cell_iff _ _).mpr
    intro j
    exact (H i j ((Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)))).symm.trans
      ((mem_cell_iff _ _).mp (heU i (Set.mem_univ i)) j)
  have transfer {u v : I→ℕ→Fin m} (hu : u∈jointStopCell ℓ) (hv : v∈jointStopCell ℓ)
      (huG : u∈jointStopCell e∩(jointKeyTail e ⁻¹' (⋃ w∈G,jointCell w))) :
      v∈jointStopCell e∩(jointKeyTail e ⁻¹' (⋃ w∈G,jointCell w)) := by
    obtain ⟨hV,hTail⟩ := direction hu hv huG.1
    have h : jointKeyTail e u∈⋃ w∈G,jointCell w := huG.2
    obtain ⟨w,hG⟩ := mem_iUnion.mp h
    obtain ⟨hw,huW⟩ := mem_iUnion.mp hG
    refine ⟨hV,?_⟩
    change jointKeyTail e v∈⋃ w∈G,jointCell w
    refine mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,fun i _=>?_⟩⟩
    apply (mem_cell_iff _ _).mpr
    intro j
    exact (hTail i j j.2).symm.trans ((mem_cell_iff _ _).mp (huW i (Set.mem_univ i)) j)
  exact ⟨⟨fun H=>(direction hx hy H).1,fun H=>(direction hy hx H).1⟩,
    ⟨transfer hx hy,transfer hy hx⟩⟩


end MultiplicativeConvolutions.ProductCutRefinement
