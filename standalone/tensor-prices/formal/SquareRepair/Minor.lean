module
public import SquareRepair.Cube

/-!
# Matrix pivoting with slot constraints

Rows and columns are abstract and need not have finite ambient types.
Only a finite pool is used at any one step.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {K R C : Type*} [Field K]

def block (A : Matrix R C K) (S : Finset (R × C)) : Matrix S S K :=
  Matrix.of fun x y => A x.val.1 y.val.2

def Nonsingular (A : Matrix R C K) (S : Finset (R × C)) : Prop :=
  Function.Injective (block A S).mulVecLin

lemma minor_eval (A : Matrix R C K) (S : Finset (R × C))
    (x : R × C → K) (p : S) :
    (block A S).mulVecLin (fun e => x e.val) p = ∑ q ∈ S, A p.val.1 q.2 * x q := by
  rw [← sum_coe_sort]
  rfl

lemma minor_iff (A : Matrix R C K) (S : Finset (R × C)) :
    Nonsingular A S ↔ ∀ x : R × C → K,
      (∀ p ∈ S, (∑ q ∈ S, A p.1 q.2 * x q) = 0) → ∀ q ∈ S, x q = 0 := by
  classical
  rw [Nonsingular, injective_iff_map_eq_zero]
  constructor
  · intro h x hx q hq
    have he := h (fun e => x e.val) (by
      funext p
      rw [minor_eval]; exact hx _ p.property)
    exact congrFun he ⟨q,hq⟩
  intro h x hx
  let y := fun q => if hq : q ∈ S then x ⟨q,hq⟩ else 0
  have he : (fun e : S => y e.val) = x := by funext e; simp [y, e.property]
  rw [← he] at hx ⊢
  have hh := h y (by
    intro p hp
    rw [← minor_eval A S y ⟨p,hp⟩, hx]
    rfl)
  exact funext fun q => hh _ q.property

/-- Interpolate every column on the chosen rows. -/
lemma solve_minor (A : Matrix R C K) (S : Finset (R × C)) (h : Nonsingular A S) :
    ∃ b : C → R × C → K, ∀ c, ∀ p ∈ S, (∑ q ∈ S, A p.1 q.2 * b c q) = A p.1 c := by
  classical
  have hs : Function.Surjective (block A S).mulVecLin :=
    LinearMap.injective_iff_surjective.mp h
  choose y hy using fun c : C => hs (fun p => A p.val.1 c)
  let b (c : C) (q : R × C) := if hq : q ∈ S then y c ⟨q,hq⟩ else 0
  refine ⟨b, fun c p hp => ?_⟩
  have he : (fun e : S => b c e.val) = y c := by funext e; simp [b, e.property]
  rw [← minor_eval A S (b c) ⟨p,hp⟩, he, hy]

/-- A nonzero residual gives a legal algebraic pivot. -/
lemma insert_minor [DecidableEq R] [DecidableEq C]
    (A : Matrix R C K) (S : Finset (R × C)) (h : Nonsingular A S)
    (a : R × C) (ha : a ∉ S) (b : R × C → K)
    (hb : ∀ p ∈ S, (∑ q ∈ S, A p.1 q.2 * b q) = A p.1 a.2)
    (hz : (∑ q ∈ S, A a.1 q.2 * b q) ≠ A a.1 a.2) :
    Nonsingular A (insert a S) := by
  rw [minor_iff]
  intro x hx
  have hrow (p) (hp : p ∈ insert a S) :
      (∑ q ∈ S, A p.1 q.2 * x q) = -(A p.1 a.2 * x a) := by
    have h0 := hx p hp
    rw [sum_insert ha, add_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have he : ∀ p ∈ S, x p + b p * x a = 0 := by
    apply (minor_iff A S).mp h (fun p => x p + b p * x a)
    intro p hp
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, hb p hp,
      hrow p (mem_insert_of_mem hp), neg_add_cancel]
  have h0 : ((∑ q ∈ S, A a.1 q.2 * b q) - A a.1 a.2) * x a = 0 := by
    have hh : (∑ q ∈ S, A a.1 q.2 * (x q + b q * x a)) = 0 :=
      sum_eq_zero fun q hq => by rw [he q hq, mul_zero]
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul,
      hrow a (mem_insert_self _ _)] at hh
    rw [sub_mul, sub_eq_add_neg, add_comm]
    exact hh
  have hx0 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hz)
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact hx0
  simpa [hx0] using he q hq

end
end PhasePrices.SquareRepair
