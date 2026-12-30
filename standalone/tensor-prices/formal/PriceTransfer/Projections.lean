module
public import PriceTransfer.Coupling
public import PriceTransfer.Masks

@[expose] public section

/-!
# Common projections from two extensions on the full frequency group

The two extensions kill all earlier frequencies. Each extension also
kills one side of the later frequencies. Their restrictions to the
current level agree. This is exactly the algebra required to recover a
projected prefix frequency from either strict tail.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {X : Type*} [AddCommGroup X]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A B G : ι → Type*} [∀ i, AddCommGroup (G i)]
    {χ : ∀ i, A i → Dual X} {ψ : ∀ i, B i → Dual X}

/-- The two additive extensions at a level. -/
structure Projections (χ : ∀ i, A i → Dual X) (ψ : ∀ i, B i → Dual X)
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] where
  left : ∀ i, Dual X →+ G i
  right : ∀ i, Dual X →+ G i
  earlier : ∀ i j, j < i → ∀ a b,
    left i (χ j a + ψ j b) = 0 ∧ right i (χ j a + ψ j b) = 0
  agree : ∀ i a b, right i (χ i a + ψ i b) = left i (χ i a + ψ i b)
  later : ∀ i j, i < j → ∀ a b,
    left i (ψ j b) = 0 ∧ right i (χ j a) = 0

def joint (χ : ∀ i, A i → Dual X) (ψ : ∀ i, B i → Dual X) (i : ι)
    (v : A i × B i) : Dual X := χ i v.1 + ψ i v.2

def pairLists (x : ∀ i, A i) (y : ∀ i, B i) (i : ι) : A i × B i := (x i, y i)

/-- A complete frequency matching. -/
def Matched (χ : ∀ i, A i → Dual X) (ψ : ∀ i, B i → Dual X)
    (e : (∀ i, A i) ≃ (∀ i, B i)) : Prop :=
  ∀ x y, (∑ i, (χ i (x i) + ψ i (y i))) = 0 ↔ e x = y

namespace Projections

variable (P : Projections χ ψ G)

def p (i : ι) (a : A i) : G i := P.left i (χ i a)
def q (i : ι) (b : B i) : G i := P.left i (ψ i b)

def predictA (i : ι) (x : ∀ i, A i) : G i :=
  -(∑ j with i < j, P.left i (χ j (x j)))

def predictB (i : ι) (y : ∀ i, B i) : G i :=
  -(∑ j with i < j, P.right i (ψ j (y j)))

lemma futureA : Future P.predictA := by
  intro i j hj x a
  unfold predictA
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [Function.update_of_ne (lt_of_le_of_lt hj (mem_filter.mp ht).2).ne']

lemma futureB : Future P.predictB := by
  intro i j hj y b
  unfold predictB
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [Function.update_of_ne (lt_of_le_of_lt hj (mem_filter.mp ht).2).ne']

lemma prefix_label (i : ι) (x : ∀ i, A i) (y : ∀ i, B i) :
    P.left i (freq (joint χ ψ) (univ.filter (· ≤ i)) (pairLists x y)) =
      P.p i (x i) + P.q i (y i) ∧
    P.right i (freq (joint χ ψ) (univ.filter (· ≤ i)) (pairLists x y)) =
      P.p i (x i) + P.q i (y i) := by
  simp only [freq, joint, pairLists, map_sum]
  constructor
  · rw [sum_eq_single_of_mem i (by simp)]
    · exact map_add _ _ _
    · exact fun j hj hn => (P.earlier i j (lt_of_le_of_ne (mem_filter.mp hj).2 hn) _ _).1
  · rw [sum_eq_single_of_mem i (by simp)]
    · rw [P.agree]
      exact map_add _ _ _
    · exact fun j hj hn => (P.earlier i j (lt_of_le_of_ne (mem_filter.mp hj).2 hn) _ _).2

variable {e : (∀ i, A i) ≃ (∀ i, B i)}

lemma predicted (he : Matched χ ψ e) (i : ι) (x : ∀ i, A i) :
    P.predictA i x = P.p i (x i) + P.q i (e x i) ∧
    P.predictB i (e x) = P.p i (x i) + P.q i (e x i) := by
  let f j := χ j (x j) + ψ j (e x j)
  have hz : (∑ j with j ≤ i, f j) + (∑ j with i < j, f j) = 0 := by
    simpa only [not_le] using (sum_filter_add_sum_filter_not univ (· ≤ i) f).trans
      ((he x (e x)).mpr rfl)
  have hl := P.prefix_label i x (e x)
  change P.left i (∑ j with j ≤ i, f j) = _ ∧ P.right i (∑ j with j ≤ i, f j) = _ at hl
  constructor
  · have h := congrArg (P.left i) hz
    rw [map_add, hl.1, map_zero, map_sum] at h
    have ha : ∑ j with i < j, P.left i (f j) = ∑ j with i < j, P.left i (χ j (x j)) := by
      apply sum_congr rfl
      intro j hj
      rw [show f j = _ from rfl, map_add, (P.later i j (mem_filter.mp hj).2 (x j) (e x j)).1,
        add_zero]
    rw [ha] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · have h := congrArg (P.right i) hz
    rw [map_add, hl.2, map_zero, map_sum] at h
    have hb : ∑ j with i < j, P.right i (f j) = ∑ j with i < j, P.right i (ψ j (e x j)) := by
      apply sum_congr rfl
      intro j hj
      rw [show f j = _ from rfl, map_add, (P.later i j (mem_filter.mp hj).2 (x j) (e x j)).2,
        zero_add]
    rw [hb] at h
    exact (eq_neg_of_add_eq_zero_left h).symm

/-- Realize the hypotheses of the triangular Hellinger bound. -/
def common (he : Matched χ ψ e) : Common e P.p P.q where
  left := P.predictA
  right := P.predictB
  left_future := P.futureA
  right_future := P.futureB
  left_eq i x := (P.predicted he i x).1
  right_eq i x := (P.predicted he i x).2.trans (P.predicted he i x).1.symm

end Projections

end
end PhasePrices.Transfer
