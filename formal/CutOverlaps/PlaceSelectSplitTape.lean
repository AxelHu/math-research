import CutOverlaps.PlaceSelectSplitRate

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

def tax (d : Disks.Ground F K D I V i r) : ℝ := 2*toll d

theorem tax_nn (d : Disks.Ground F K D I V i r) : 0 ≤ tax d :=
  mul_nonneg (by norm_num) (toll_nn d)

def fee (d : Disks.Ground F K D I V i r) (U : List A) := loss φ I U + tax d

theorem fee_nn (d : Disks.Ground F K D I V i r) (U : List A) : 0 ≤ fee d U :=
  add_nonneg (loss_nn d U) (tax_nn d)

theorem fee_join (d : Disks.Ground F K D I V i r) (U W : List A) :
    fee d (U++W) ≤ fee d U + fee d W := by
  unfold fee tax
  linarith only [cost_upper d U W,toll_nn d]

theorem expand (d : Disks.Ground F K D I V i r) (U : List A) (hx : x ∈ I) (hy : y ∈ I) :
    tolerance (fee d U) * dist x y ≤ dist (run U x) (run U y) := by
  rw [fee,tax,two_mul,←add_assoc]
  exact inverse d U hx hy

def pure (U : List A) : Test A := fun g => g U

def join (T R : Test A) : Test A :=
  fun g => T (fun U => R (fun V => g (U ++ V)))

omit [Fintype A] in
theorem left (T : Test A) : join (pure []) T = T := by
  funext g
  simp only [join,pure,List.nil_append]

omit [Fintype A] in
theorem right (T : Test A) : join T (pure []) = T := by
  funext g
  simp only [join,pure,List.append_nil]

omit [Fintype A] in
theorem assoc (T R Q : Test A) : join (join T R) Q = join T (join R Q) := by
  funext g
  simp only [join,List.append_assoc]

structure Slot (d : Disks.Ground F K D I V i r) (n : ℕ) (a : ℝ)
    (s : ℕ) (c : ℝ) where
  X : Type
  [finite : Fintype X]
  [live : Nonempty X]
  w : X → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  word : X → List A
  single : s ≤ 1
  extra : 0 ≤ c
  deep : ∀ i, s*(n:ℝ) ≤ loss φ I (word i)
  width : ∀ i, fee d (word i) ≤ s*n+c
  light : s = 1 → ∀ i, w i ≤ tolerance a
  gap : s = 1 → ∀ i j, i ≠ j → ∀ x ∈ I, ∀ y ∈ I,
    tolerance (n+c) ≤ dist (run (word i) x) (run (word j) y)

attribute [instance] Slot.finite Slot.live

def Slot.follow (S : Slot d n a s c) (tail : S.X → Test A) : Test A :=
  fun g => ∑ i, S.w i * tail i (fun U => g ((S.word i) ++ U))

theorem Slot.average (S : Slot d n a s c) {f : S.X → ℝ}
    (le : ∀ i, f i ≤ b) : ∑ i, S.w i * f i ≤ b := by
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (le i) (S.nn i))).trans_eq ?_
  rw [←Finset.sum_mul,S.total,one_mul]

inductive Tape (d : Disks.Ground F K D I V i r) (n : ℕ) (a : ℝ) :
    ℕ → ℝ → Test A → Prop
  | nil {c : ℝ} (nn : 0 ≤ c) : Tape d n a 0 c (pure [])
  | put {s k : ℕ} {c e : ℝ} (S : Slot d n a s c) {tail : S.X → Test A}
      (rest : ∀ i, Tape d n a k e (tail i)) :
      Tape d n a (s+k) (c+e) (S.follow tail)

theorem Tape.extra (h : Tape d n a k c T) : 0 ≤ c := by
  induction h with
  | nil nn => exact nn
  | put S _ ih => exact add_nonneg S.extra (ih (Classical.arbitrary _))

theorem Tape.weaken (h : Tape d n a k c T) (le : c ≤ b) :
    Tape d n a k b T := by
  induction h generalizing b with
  | nil hn => exact .nil (hn.trans le)
  | @put s k c e S tail _ ih =>
    have eq : b = c+(b-c) := by ring
    rw [eq]
    exact .put S (fun i => ih i (by linarith only [le]))

theorem Tape.concat (h : Tape d n a k c T) (r : Tape d n a l δ R) :
    Tape d n a (k+l) (c+δ) (join T R) := by
  induction h with
  | nil nn =>
    rw [left,Nat.zero_add]
    exact r.weaken (le_add_of_nonneg_left nn)
  | @put s k c e S tail _ ih =>
    have eq : join (S.follow tail) R = S.follow (fun i => join (tail i) R) := by
      funext g
      simp only [join,Slot.follow,List.append_assoc]
    rw [eq,add_assoc,add_assoc]
    exact .put S ih

end Split

end CutOverlaps.History.Sets
