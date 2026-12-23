import CutOverlaps.PlaceSelectShieldPlaced
import CutOverlaps.PlaceSelectShieldLex

/-! An arbitrary fixed outer word, target and guard at each
position. The outer words allow a common prefix at no extra cost. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

omit [Fintype A] [Nonempty A]
variable {d l k m : ℕ} {S : Deck A}

def pack (w : List (List A)) := w.flatten

theorem pack_append (u v : List (List A)) : pack (u ++ v) = pack u ++ pack v :=
  List.flatten_append

theorem pack_last (u : List (List A)) (b : List A) : pack (u ++ [b]) = pack u ++ b := by
  simp [pack]

def start (f : Fin d → List A) (j : ℕ) := pack ((List.ofFn f).take j)

def rest (f : Fin d → List A) (j : ℕ) := pack ((List.ofFn f).drop j)

theorem start_zero (f : Fin d → List A) : start f 0 = [] := rfl

theorem start_next (f : Fin d → List A) (i : Fin d) :
    start f (i.val+1) = (start f i.val) ++ (f i) := by
  have h : i.val < (List.ofFn f).length := by simp
  unfold start
  rw [List.take_succ_eq_append_getElem h,pack_last,List.getElem_ofFn]

theorem pack_at (f : Fin d → List A) (i : ℕ) :
    pack (List.ofFn f) = (start f i) ++ (rest f i) := by
  rw [start,rest,←pack_append,List.take_append_drop]

theorem start_same {f g : Fin d → List A} (i : Fin d) (h : ∀ j < i, f j = g j) :
    start f i.val = start g i.val := by
  apply congrArg pack
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  apply h
  simp only [List.length_take,List.length_ofFn] at h₁
  exact (lt_min_iff.mp h₁).1

theorem rest_same {f g : Fin d → List A} (i : Fin d) (h : ∀ j > i, f j = g j) :
    rest f (i.val+1) = rest g (i.val+1) := by
  apply congrArg pack
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  rw [List.getElem_drop,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
  apply h
  change i.val < i.val + 1 + j
  omega

open CollisionSum

structure Pattern (S : Deck A) (d l : ℕ) where
  outer : Fin d → List A
  guard : Fin d → Word S.A l → List A
  free : ∀ i, S.Placed (guard i)

namespace Pattern
variable (h : Pattern S d l) (a b : Fin d → List A) (w : Row (Word S.A l) d)

def step (i : Fin d) := (h.outer i) ++ ((a i) ++ (h.guard i (w i)))

def incoming (i : Fin d) := (start (h.step a w) i.val) ++ (h.outer i)

def sent (i : Fin d) := (h.incoming a w i) ++ (a i)

def endAt (i : Fin d) := (h.sent a w i) ++ (h.guard i (w i))

def tail (i : Fin d) := rest (h.step a w) (i.val+1)

def product := pack (List.ofFn (h.step a w))

theorem arrived (i : Fin d) : start (h.step a w) (i.val+1) = h.endAt a w i := by
  rw [start_next]
  simp only [endAt,sent,incoming,step,List.append_assoc]

theorem factor (i : Fin d) :
    h.product a w = (h.endAt a w i) ++ (h.tail a w i) := by
  rw [product,pack_at _ (i.val+1),h.arrived,tail]

def past (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :=
  (h.sent a w i) ++ (t.pre (w i))

def next (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :=
  (h.past a w i t) ++ (S.letter (w i j))

def future (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :=
  (t.post (w i)) ++ (h.tail a w i)

theorem stepAt (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :
    h.endAt a w i = (h.next a w i t) ++ (t.post (w i)) := by
  rw [endAt,t.split]
  simp only [next,past,List.append_assoc]

theorem split (i : Fin d) {j : Fin l} (t : Division S (h.guard i) j) :
    h.product a w = (h.next a w i t) ++ (h.future a w i t) := by
  rw [h.factor _ _ i,h.stepAt _ _ i t,List.append_assoc,future]

theorem measure (cap : ∀ i, (h.step a w i).length ≤ m) (n : ℕ) (lt : n ≤ d) :
    (start (h.step a w) n).length ≤ m*n := by
  induction n with
  | zero => simp [start_zero]
  | succ n ih =>
    rw [start_next (h.step a w) ⟨n,lt⟩,List.length_append,Nat.mul_succ]
    exact Nat.add_le_add (ih (by omega)) (cap _)

theorem length (cap : ∀ i, (h.step a w i).length ≤ m) :
    (h.product a w).length ≤ m*d := by
  have eq := h.measure a w cap d le_rfl
  unfold start at eq
  rw [List.take_of_length_le (by simp)] at eq
  exact eq

end Pattern

end CutOverlaps.History.Sets.Shield
