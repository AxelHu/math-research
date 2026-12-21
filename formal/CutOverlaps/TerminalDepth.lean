import CutOverlaps.TerminalFee

/-! Telescope the price of the true endpoint across all interior start
times. The endpoint clock is truncated only after the product marker
has been revealed. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Ledger
open Cells

theorem slide (h : ℕ → ℝ) (D T : ℕ) :
    ∑ n ∈ range T, (h (n+D)-h n) =
      ∑ i ∈ range D, (h (T+i)-h i) := by
  have z := sum_range_add h T D
  rw [Nat.add_comm T D,sum_range_add] at z
  simp only [sum_sub_distrib]
  rw [show (∑ n ∈ range T, h (n+D)) = ∑ n ∈ range T, h (D+n) from
    sum_congr rfl fun _ _ => congrArg h (Nat.add_comm _ _)]
  linarith only [z]

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] (P : Measure F) [IsProbabilityMeasure P]

omit [MeasurableSingletonClass F] [Fintype F] in
theorem step {A B C : Cells F} (b : B.refines A) (a : A.refines C) :
    entropy P Set.univ B A =
      entropy P Set.univ B C - entropy P Set.univ A C := by
  have h := Shared.chain P A B C
  rw [Cells.pair_comm A B,absorbed b,Cells.pair_comm C A,absorbed a] at h
  linarith only [h]

omit [MeasurableSingletonClass F] [Fintype F] in
theorem bridge {X H V Y A B : Cells F} (start : (H.pair A).refines Y)
    (stop : ((H.pair V).pair B).refines X) :
    entropy P Set.univ X H ≤ entropy P Set.univ V Y +
      entropy P Set.univ A (blank _) + entropy P Set.univ B (blank _) := by
  have x := Shared.signal P X H V
  have y := Shared.signal P V H A
  have x' := Shared.signal P X (H.pair V) B
  have a := entropy_mono P MeasurableSet.univ A
    (show H.refines (blank _) by intro z; rw [blank_at]; exact Set.subset_univ _)
  have b := entropy_mono P MeasurableSet.univ B
    (show (H.pair V).refines (blank _) by intro z; rw [blank_at]; exact Set.subset_univ _)
  linarith only [x,y,x',a,b,Shared.known P stop,entropy_mono P MeasurableSet.univ V start]

theorem nested {E L : Type*} [PseudoMetricSpace E] (a : Dyadic E L)
    {i j : ℕ} (ij : i ≤ j) {x y : E} (eq : a.cell j y = a.cell j x) :
    a.cell i y = a.cell i x := by
  induction j,ij using Nat.le_induction with
  | base => exact eq
  | succ j _ ih => exact ih (a.finer j _ _ eq)

end CutOverlaps.Dictionary.Ledger

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Window
open Transfer Cells Tariff Ledger

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype K] {Q : Measure F} [IsProbabilityMeasure Q]
    {D : ℕ} (w : Window Q K D)
    (P : Measure F) [IsProbabilityMeasure P]

def root := label w.mark

def frame (u : ℕ) := w.root.pair
  (label (fun x => (Natural.grid K).cell (min u (Natural.depth (w.mark x))) (w.point x)))

def words := fun x => Natural.localCell (w.mark x) (w.point x)

def finalCost := entropy P Set.univ (label w.words) w.root

def height (t : ℕ) := entropy P Set.univ (w.frame t) w.root

def initial (t : ℕ) (x : F) := diff t (w.point x) (w.estimate t t x)

def finalError (t : ℕ) (x : F) :=
  if w.valid t x then diff (t+D) (w.point x) (w.estimate t (t+D) x) else 0

theorem ordered (t : ℕ) : (w.frame (t+D)).refines (w.frame t) := by
  intro x y h
  refine ⟨h.1,?_⟩
  have e : w.mark y = w.mark x := h.1
  have z := h.2
  simp only [label,byLabel,Set.mem_setOf_eq,e] at z ⊢
  exact Ledger.nested _ (min_le_min_right _ (Nat.le_add_right t D)) z

theorem height_le (u : ℕ) : w.height P u ≤ w.finalCost P := by
  have r : (w.root.pair (label w.words)).refines (w.frame u) := by
    intro x y h
    have e : w.mark y = w.mark x := h.1
    have b := (Prod.mk.inj (show Natural.localCell (w.mark y) (w.point y) =
      Natural.localCell (w.mark x) (w.point x) from h.2)).2
    rw [e] at b
    refine ⟨h.1,?_⟩
    simp only [label,byLabel,Set.mem_setOf_eq,e]
    exact Ledger.nested _ (min_le_right _ _) b
  have c := Shared.monotone P r w.root
  rw [Shared.chain,Shared.known P (show w.root.refines w.root from fun _ => Set.Subset.rfl),
    zero_add,absorbed (show w.root.refines w.root from fun _ => Set.Subset.rfl)] at c
  exact c

theorem first_known (t : ℕ) :
    ((w.history t).pair (label (w.initial t))).refines (w.frame t) := by
  intro x y h
  have e := w.tagged t x y h.1
  have a : w.estimate t t y = w.estimate t t x := center_stable _ _ _ h.1
  have b : w.initial t y = w.initial t x := h.2
  rw [initial,initial,a,diff,diff,sub_left_inj] at b
  refine ⟨e,?_⟩
  simp only [label,byLabel,Set.mem_setOf_eq,e]
  exact Ledger.nested _ (min_le_left _ _) b

theorem last_known (t : ℕ) :
    (((w.history t).pair (w.frame (t+D))).pair (label (w.finalError t))).refines
      (label (w.proxy t)) := by
  intro x y h
  have yes := w.known t x y h.1.1
  change w.proxy t y = w.proxy t x
  by_cases ok : w.valid t x
  · have eq := w.tagged t x y h.1.1
    have b := h.1.2.2
    simp only [label,byLabel,Set.mem_setOf_eq,eq,min_eq_left (w.clock _ _ ok)] at b
    have z : w.finalError t y = w.finalError t x := h.2
    simp only [finalError,yes,ok,if_true,diff,b,sub_right_inj] at z
    have a : w.estimate t t y = w.estimate t t x := center_stable _ _ _ h.1.1
    simp only [proxy,yes,ok,if_true,diff,a,z]
  simp only [proxy,yes,ok,if_false]

end CutOverlaps.Dictionary.Window
