import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Positivity

/-! A first-crossing argument for summable errors on a cylinder tree.
The reference measure is arbitrary and may have atoms. The cost at node i
includes every later charge whose representative belongs to that node. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

variable {X : Type*} {C : ℕ → Set X} {z : ℕ → X} {e : ℕ → ℝ≥0∞}

/-- Enumerate the cylinders by nondecreasing generation. -/
def OrderedCells (C : ℕ → Set X) : Prop :=
  ∀ i j, i < j → ¬ Disjoint (C i) (C j) → C j ⊆ C i

/-- The earliest selected cells among a family of tests. -/
def firstHit (C : ℕ → Set X) (bad : ℕ → Prop) : Set ℕ :=
  {i | bad i ∧ ∀ j, j < i → bad j → Disjoint (C j) (C i)}

theorem firstHit_cover (ht : OrderedCells C) (bad : ℕ → Prop) :
    {x | ∃ i, bad i ∧ x ∈ C i} ⊆ ⋃ i : firstHit C bad, C i := by
  classical
  intro x hx
  change ∃ i, bad i ∧ x ∈ C i at hx
  let i := Nat.find hx
  have hi : bad i ∧ x ∈ C i := Nat.find_spec hx
  have hfirst : i ∈ firstHit C bad := by
    refine ⟨hi.1, ?_⟩
    intro j hji hj
    by_contra h
    exact (Nat.find_min hx hji) ⟨hj, ht j i hji h hi.2⟩
  exact mem_iUnion.mpr ⟨⟨i, hfirst⟩, hi.2⟩

theorem firstHit_disjoint (C : ℕ → Set X) (bad : ℕ → Prop)
    (i j : firstHit C bad) (hne : i ≠ j) : Disjoint (C i) (C j) := by
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from
      fun h => hne (Subtype.ext h)) with h | h
  · exact j.property.2 _ h i.property.1
  · exact (i.property.2 _ h j.property.1).symm

open Classical in
/-- Descendant charges are bounded above by this expression. -/
def cost (C : ℕ → Set X) (z : ℕ → X) (e : ℕ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  ∑' k, if i ≤ k ∧ z k ∈ C i then e k else 0

theorem firstHit_cost (C : ℕ → Set X) (z : ℕ → X) (e : ℕ → ℝ≥0∞)
    (s : Finset ℕ) (bad : ℕ → Prop) (hlate : ∀ i, bad i → s.sup id < i) :
    ∑' i : firstHit C bad, cost C z e i ≤ ∑' k : {k // k ∉ s}, e k := by
  classical
  unfold cost
  rw [ENNReal.tsum_comm]
  change _ ≤ ∑' k : {k : ℕ | k ∉ s}, e k
  rw [tsum_subtype]
  refine ENNReal.tsum_le_tsum ?_
  intro k
  by_cases h : ∃ i : firstHit C bad, i.val ≤ k ∧ z k ∈ C i
  · obtain ⟨i, hi, hmem⟩ := h
    have hk : k ∉ s := by
      intro hks
      have hle : k ≤ s.sup id := Finset.le_sup (f := id) hks
      exact (not_lt_of_ge (hi.trans hle)) (hlate i i.property.1)
    rw [tsum_eq_single i, if_pos ⟨hi, hmem⟩, Set.indicator_of_mem
      (show k ∈ {k : ℕ | k ∉ s} from hk)]
    · intro j hji
      exact if_neg (fun h => Set.disjoint_left.mp (firstHit_disjoint C bad j i hji) h.2 hmem)
  · have hzero : ∀ i : firstHit C bad, ¬(i.val ≤ k ∧ z k ∈ C i) :=
      fun i hi => h ⟨i, hi⟩
    simp [hzero]

variable [MeasurableSpace X] {μ : Measure X}

theorem ae_cost_le (ht : OrderedCells C) (hs : ∑' k, e k ≠ ∞)
    (z : ℕ → X) {a : ℝ≥0∞} (ha : 0 < a) :
    ∀ᵐ x ∂μ, ∀ᶠ i in atTop, x ∈ C i → cost C z e i ≤ a * μ (C i) := by
  classical
  rw [ae_iff]
  let Z := {x | ¬ ∀ᶠ i in atTop, x ∈ C i → cost C z e i ≤ a * μ (C i)}
  have hz : a * μ Z ≤ 0 := by
    refine ge_of_tendsto' (ENNReal.tendsto_tsum_compl_atTop_zero hs) ?_
    intro s
    let bad : ℕ → Prop := fun i => s.sup id < i ∧ a * μ (C i) < cost C z e i
    have hcov : Z ⊆ ⋃ i : firstHit C bad, C i := by
      refine Subset.trans ?_ (firstHit_cover ht bad)
      intro x hx
      change ¬ ∀ᶠ i in atTop, x ∈ C i → cost C z e i ≤ a * μ (C i) at hx
      rw [eventually_atTop] at hx
      push Not at hx
      obtain ⟨i, hi, hmem, hbad⟩ := hx (s.sup id + 1)
      exact ⟨i, ⟨hi, hbad⟩, hmem⟩
    calc
      _ ≤ a * ∑' i : firstHit C bad, μ (C i) :=
        mul_le_mul_right (measure_mono hcov |>.trans (measure_iUnion_le _)) _
      _ = ∑' i : firstHit C bad, a * μ (C i) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i : firstHit C bad, cost C z e i :=
        ENNReal.tsum_le_tsum (fun i => i.property.1.2.le)
      _ ≤ _ := firstHit_cost C z e s bad (fun _ h => h.1)
  exact (mul_eq_zero.mp (bot_unique hz)).resolve_left ha.ne'

end SliceCoarea
