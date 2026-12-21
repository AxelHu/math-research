import CutOverlaps.FrameInvoice
import CutOverlaps.WordTerminal

/-! Deterministic rows of the spelling experiment. Both clocks are computed from
the exact ordered list of multipliers. In particular, a zero-length clock
interval does not insert a fictitious current observation. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

def productAt (b : ℕ) (x : Samples q) :=
  before ((a.frames s c).marks q x) b

def tickAt (b : ℕ) (x : Samples q) := (a.productAt s c q b x).level

def firstRows (m b : ℕ) := univ.filter (fun i : Fin m => i.val < b)

def totalAt (b : ℕ) (x : Samples q) :=
  ∑ i ∈ firstRows m b, a.location s c q i x

variable (x : Samples q)

theorem product_succ (j : Fin m) :
    a.productAt s c q (j.val+1) x =
      a.productAt s c q j.val x * (a.frames s c).marks q x j :=
  before_succ _ j

theorem first_succ (j : Fin m) :
    firstRows m (j.val+1) = insert j (firstRows m j.val) := by
  ext i
  simp only [firstRows,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

theorem total_succ (j : Fin m) :
    a.totalAt s c q (j.val+1) x = a.totalAt s c q j.val x + a.location s c q j x := by
  rw [totalAt,first_succ,sum_insert (by simp [firstRows]),add_comm]
  rfl

theorem tick_zero : a.tickAt s c q 0 x = 0 := by
  change ⌈bits 1⌉₊ = 0
  simp [bits]

theorem ratio_le (i b : ℕ) (h : i ≤ b) :
    (a.productAt s c q b x).ratio ≤ (a.productAt s c q i x).ratio := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    let w := extend ((a.frames s c).marks q x)
    exact (mul_le_of_le_one_right (a.productAt s c q b x).pos.le (w b).small).trans ih

theorem tick_mono : Monotone (fun j => a.tickAt s c q j x) := by
  intro i j h
  exact Nat.ceil_mono (Angles.bits_mono (a.productAt s c q j x).pos (a.ratio_le s c q x i j h))

def current (D t : ℕ) (j : Fin m) :=
  a.tickAt s c q j.val x ≤ t ∧ t+D < a.tickAt s c q (j.val+1) x

variable {a s c q x} {D t : ℕ} {j : Fin m}

theorem current.interior (h : a.current s c q x D t j) :
    (a.frames s c).interior q D t x := by
  have m0 := a.tick_mono s c q x
  refine ⟨h.2.trans_le (m0 j.isLt),fun i => ?_⟩
  rcases le_or_gt (i.val+1) j.val with l|l
  · exact Or.inl ((m0 l).trans h.1)
  exact Or.inr (h.2.trans_le (m0 l))

theorem current.old (h : a.current s c q x D t j) :
    (a.frames s c).old q t x = firstRows m j.val := by
  have mono := a.tick_mono s c q x
  ext i
  simp only [Frames.old,firstRows,mem_filter,mem_univ,true_and]
  change a.tickAt s c q (i.val+1) x ≤ t ↔ i.val < j.val
  refine ⟨fun l => ?_,fun l => (mono (show i.val+1 ≤ j.val from l)).trans h.1⟩
  by_contra! bad
  exact (not_le_of_gt (Nat.le_add_right t D |>.trans_lt h.2))
    ((mono (Nat.succ_le_succ bad)).trans l)

theorem current.fresh (h : a.current s c q x D t j) :
    j ∉ (a.frames s c).old q t x := by
  rw [h.old]
  simp [firstRows]

theorem current.partial (h : a.current s c q x D t j) :
    (a.frames s c).partialValue q (insert j ((a.frames s c).old q t x)) =
      a.totalAt s c q (j.val+1) := by
  rw [h.old,← first_succ]
  rfl

theorem current.unique (h : a.current s c q x D t j) {i : Fin m}
    (b : a.current s c q x D t i) : j = i := by
  have h₁ := h.fresh
  have h₂ := b.fresh
  rw [b.old] at h₁
  rw [h.old] at h₂
  simp only [firstRows,mem_filter,mem_univ,true_and,not_lt] at h₁ h₂
  exact Fin.ext (le_antisymm h₂ h₁)

theorem interior_iff :
    (a.frames s c).interior q D t x ↔ ∃ j, a.current s c q x D t j := by
  refine ⟨fun h => ?_,fun ⟨_,g⟩ => g.interior⟩
  have hex : ∃ i, t+D < a.tickAt s c q i x := ⟨m,h.1⟩
  obtain ⟨b,live,minimal⟩ := Nat.find_spec hex |> fun g =>
    (show ∃ b, t+D < a.tickAt s c q b x ∧
        ∀ i, i < b → ¬ t+D < a.tickAt s c q i x from
      ⟨_,g,fun _ l => Nat.find_min hex l⟩)
  have bm : b ≤ m := le_of_not_gt fun gt => minimal m gt h.1
  cases b with
  | zero => rw [tick_zero] at live; omega
  | succ i =>
    refine ⟨⟨i,bm⟩,?_,live⟩
    change a.tickAt s c q i x ≤ t
    cases i with
    | zero => rw [tick_zero]; exact Nat.zero_le _
    | succ i =>
      exact (h.2 ⟨i,by omega⟩).resolve_right (minimal (i+1) (by omega))

end CutOverlaps.Dictionary.Layout
