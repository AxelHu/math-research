import ConditionalPowers.ClockComposition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Compare two clocks fed identical letters and localized starting
delays. Their parser can differ only in short intervals around
renewal boundaries, even with arbitrary real durations. -/
noncomputable section
namespace ConditionalPowers.ClockCoupling
open MeasureTheory Set Finset OrdinaryStop ClockComposition
open scoped ENNReal

variable {A : Type*}

def boundaryWindow (d : A→ℝ) (z : ℕ→A) (a b : ℝ) (i : ℕ) : Set ℝ :=
  Icc (min a b+elapsed d z i) (max a b+elapsed d z i)

theorem mismatch_in_boundary (d : A→ℝ) (z : ℕ→A) (a b t : ℝ) (N : ℕ)
    (hA : ∀ x,t-a≤elapsed d x N) (hB : ∀ x,t-b≤elapsed d x N)
    (h : cutIndex d (t-a) N hA z≠cutIndex d (t-b) N hB z) :
    ∃ i ≤ N, t∈boundaryWindow d z a b i := by
  rcases lt_or_gt_of_ne h with h₁|h₂
  · let i := cutIndex d (t-a) N hA z
    have ha := cutIndex_hits d (t-a) N hA z
    have hb := lt_of_not_ge (cut_before_not_hit d (t-b) N hB z h₁)
    change t-a≤elapsed d z i at ha
    change elapsed d z i<t-b at hb
    refine ⟨i,cutIndex_le d (t-a) N hA z,?_⟩
    change min a b+elapsed d z i≤t ∧ t≤max a b+elapsed d z i
    constructor
    · linarith only [hb,min_le_right a b]
    · linarith only [ha,le_max_left a b]
  · let i := cutIndex d (t-b) N hB z
    have hb := cutIndex_hits d (t-b) N hB z
    have ha := lt_of_not_ge (cut_before_not_hit d (t-a) N hA z h₂)
    change t-b≤elapsed d z i at hb
    change elapsed d z i<t-a at ha
    refine ⟨i,cutIndex_le d (t-b) N hB z,?_⟩
    change min a b+elapsed d z i≤t ∧ t≤max a b+elapsed d z i
    constructor
    · linarith only [ha,min_le_left a b]
    · linarith only [hb,le_max_right a b]

theorem boundary_volume (d : A→ℝ) (z : ℕ→A) (a b : ℝ) (i : ℕ) :
    volume (boundaryWindow d z a b i)=ENNReal.ofReal |a-b| := by
  rw [boundaryWindow,Real.volume_Icc]
  congr 1
  by_cases h : a≤b
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have h' := le_of_not_ge h
    rw [min_eq_right h',max_eq_left h',abs_of_nonneg (sub_nonneg.mpr h')]
    ring

/-- A deterministic bound for the Lebesgue cost of times on which
the synchronized-letter coupling does not use the same word. -/
theorem mismatch_time_volume (d : A→ℝ) (z : ℕ→A) (a b : ℝ) (N : ℕ) (E : Set ℝ)
    (hE : ∀ t∈E, ∃ (hA : ∀ x,t-a≤elapsed d x N) (hB : ∀ x,t-b≤elapsed d x N),
        cutIndex d (t-a) N hA z≠cutIndex d (t-b) N hB z) :
    volume E≤((N+1:ℕ):ℝ≥0∞)*ENNReal.ofReal |a-b| := by
  let F := Finset.range (N+1)
  have hSub : E ⊆ ⋃ i∈F,boundaryWindow d z a b i := by
    intro t ht
    obtain ⟨hA,hB,h⟩ := hE t ht
    obtain ⟨i,hi,hI⟩ := mismatch_in_boundary d z a b t N hA hB h
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hI⟩⟩
  calc
    _ ≤ volume (⋃ i∈F,boundaryWindow d z a b i) := measure_mono hSub
    _ ≤ ∑ i∈F,volume (boundaryWindow d z a b i) := measure_biUnion_finset_le _ _
    _ = _ := by simp [boundary_volume,F,nsmul_eq_mul]

#print axioms mismatch_in_boundary
#print axioms mismatch_time_volume
end ConditionalPowers.ClockCoupling
