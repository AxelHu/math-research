module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Splitting the two slices of an endpoint table

Each entry is a price bound at one choice of endpoints. Splitting at
coordinate i replaces one slice by its minimum with a translate of the
other slice. The interval of differences in that coordinate is bisected.
Every other difference stays in its old interval.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

abbrev Corner (I : Type*) := I → Bool
abbrev Table (I : Type*) := Corner I → ℝ

variable {I : Type*} [DecidableEq I]

def gap (T : Table I) (i : I) (x : Corner I) : ℝ :=
  T (Function.update x i false) - T (Function.update x i true)

def child (T : Table I) (i : I) (c : ℝ) (b : Bool) (x : Corner I) : ℝ :=
  if x i = b then min (T x) (T (Function.update x i (!b)) + if b then -c else c)
  else T x

theorem child_le (T : Table I) (i : I) (c : ℝ) (b : Bool) :
    child T i c b ≤ T := by
  intro x
  unfold child
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem gap_child (T : Table I) (i : I) (c : ℝ) (b : Bool) (x : Corner I) :
    gap (child T i c b) i x = if b then max (gap T i x) c else min (gap T i x) c := by
  cases b
  · simp [gap,child,← min_sub_sub_right]
  · simp [gap,child,← max_sub_sub_left]

private theorem min_interval {a b c d l u : ℝ} (h : l ≤ a-b ∧ a-b ≤ u)
    (h' : l ≤ c-d ∧ c-d ≤ u) : l ≤ min a c - min b d ∧ min a c - min b d ≤ u := by
  constructor
  · rw [le_sub_iff_add_le,le_min_iff]
    exact ⟨(add_le_add le_rfl (min_le_left _ _)).trans (by linarith),
      (add_le_add le_rfl (min_le_right _ _)).trans (by linarith)⟩
  · rw [sub_le_iff_le_add,← min_add_add_left,le_min_iff]
    exact ⟨(min_le_left _ _).trans (by linarith),(min_le_right _ _).trans (by linarith)⟩

def BoundedGaps (T : Table I) (a r : I → ℝ) : Prop :=
  ∀ i x, |gap T i x - a i| ≤ r i

theorem BoundedGaps.other {T : Table I} {a r : I → ℝ} (h : BoundedGaps T a r)
    {i j : I} (hne : j ≠ i) (c : ℝ) (b : Bool) (x : Corner I) :
    |gap (child T i c b) j x - a j| ≤ r j := by
  unfold gap child
  rw [Function.update_of_ne hne.symm,Function.update_of_ne hne.symm]
  split
  · rw [Function.update_comm hne,Function.update_comm hne]
    have hx := abs_le.mp (h j x)
    have hy := abs_le.mp (h j (Function.update x i (!b)))
    unfold gap at hx hy
    rw [abs_le,sub_le_iff_le_add,le_sub_iff_add_le]
    apply min_interval
    · constructor <;> linarith
    · constructor <;> linarith
  · exact h j x

/-- Centers shift by the new radius in the selected coordinate. -/
def shift (a r : I → ℝ) (i : I) (b : Bool) : I → ℝ :=
  Function.update a i (a i + if b then r i / 2 else -(r i / 2))

def halve (r : I → ℝ) (i : I) : I → ℝ := Function.update r i (r i / 2)

theorem BoundedGaps.split_center {T : Table I} {a r : I → ℝ} (h : BoundedGaps T a r)
    (i : I) (b : Bool) :
    BoundedGaps (child T i (a i) b) (shift a r i b) (halve r i) := by
  intro j x
  by_cases he : j = i
  · subst j
    have hx := abs_le.mp (h i x)
    rw [gap_child,shift,halve,Function.update_self,Function.update_self,abs_le]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · rcases le_total (gap T i x) (a i) with hle|hle
      · rw [min_eq_left hle]
        constructor <;> linarith
      · rw [min_eq_right hle]
        constructor <;> linarith
    · rcases le_total (gap T i x) (a i) with hle|hle
      · rw [max_eq_right hle]
        constructor <;> linarith
      · rw [max_eq_left hle]
        constructor <;> linarith
  · rw [shift,halve,Function.update_of_ne he,Function.update_of_ne he]
    exact h.other he _ _ _

/-- In particular all future splitting centers obey the initial cap. -/
theorem shift_cap {T : Table I} {a r D : I → ℝ} (h : BoundedGaps T a r)
    (hc : ∀ j, |a j| + r j ≤ D j) (i : I) (b : Bool) (j : I) :
    |shift a r i b j| + halve r i j ≤ D j := by
  by_cases he : j = i
  · subst j
    have hp := (abs_nonneg _).trans (h i (fun _ => false))
    rw [shift,halve,Function.update_self,Function.update_self]
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,abs_neg,
      abs_of_nonneg (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2))] <;> linarith [hc i]
  · rw [shift,halve,Function.update_of_ne he,Function.update_of_ne he]
    exact hc j

end PhasePrices.Plane
