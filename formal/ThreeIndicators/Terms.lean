import ThreeIndicators.Slots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
A symbolic list of monomials records a bivariate polynomial with natural
coefficients. The list is only used in the soundness proof.
-/

namespace ThreeIndicators
open Finset

abbrev Pair := ℕ × ℕ

def product (t s : List Pair) : List Pair :=
  t.flatMap fun x => s.map fun y => (x.1+y.1,x.2+y.2)

def total {R : Type*} [CommSemiring R] (u v : R) (t : List Pair) : R :=
  (t.map fun x => u^x.1*v^x.2).sum

variable {R : Type*} [CommSemiring R] {u v : R} {d e : ℕ}

theorem total_append (u v : R) (t s : List Pair) :
    total u v (t ++ s) = total u v t + total u v s := by
  simp [total]

theorem total_shift (u v : R) (x : Pair) (s : List Pair) :
    total u v (s.map fun y => (x.1+y.1,x.2+y.2)) = u^x.1*v^x.2 * total u v s := by
  induction s with
  | nil => simp [total]
  | cons y s ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,pow_add,pow_add]
    ring

theorem total_product (u v : R) (t s : List Pair) :
    total u v (product t s) = total u v t * total u v s := by
  induction t with
  | nil => simp [product,total]
  | cons x t ih =>
    change total u v ((s.map fun y => (x.1+y.1,x.2+y.2)) ++ product t s) =
      (u^x.1*v^x.2 + total u v t) * total u v s
    rw [total_append,total_shift,ih,add_mul]

structure Terms (d : ℕ) where
  items : List Pair
  bound : ∀ p ∈ items, p.1 + p.2 ≤ d

namespace Terms

def lit (d n : ℕ) : Terms d :=
  ⟨List.replicate n (0,0),by
    intro p hp
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hp
    simp⟩

def first : Terms 1 := ⟨[(1,0)],by simp⟩
def second : Terms 1 := ⟨[(0,1)],by simp⟩

def plus (x : Terms d) (y : Terms e) : Terms (max d e) :=
  ⟨x.items ++ y.items, by
    intro p hp
    rcases List.mem_append.mp hp with hx | hy
    · exact (x.bound p hx).trans (le_max_left _ _)
    · exact (y.bound p hy).trans (le_max_right _ _)⟩

def add (x y : Terms d) : Terms d :=
  ⟨x.items ++ y.items, by
    intro p hp
    exact (List.mem_append.mp hp).elim (x.bound p) (y.bound p)⟩

def times (x : Terms d) (y : Terms e) : Terms (d+e) :=
  ⟨product x.items y.items, by
    intro p hp
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    have := x.bound a ha
    have := y.bound b hb
    dsimp
    omega⟩

def scale (x : Terms d) (k : ℕ) : Terms d := x.times (lit 0 k)

def atPoint (u v : R) (x : Terms d) := total u v x.items

@[simp] theorem at_lit (u v : R) (d n : ℕ) : atPoint u v (lit d n) = n := by
  induction n with
  | zero => simp [atPoint,lit,total]
  | succ n ih =>
    simp only [atPoint,lit,total] at ih ⊢
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih]
    simp [add_comm]

@[simp] theorem at_first (u v : R) : atPoint u v first = u := by
  simp [atPoint,first,total]

@[simp] theorem at_second (u v : R) : atPoint u v second = v := by
  simp [atPoint,second,total]

@[simp] theorem at_plus (u v : R) (x : Terms d) (y : Terms e) :
    atPoint u v (x.plus y) = atPoint u v x + atPoint u v y :=
  total_append u v _ _

@[simp] theorem at_add (u v : R) (x y : Terms d) :
    atPoint u v (x.add y) = atPoint u v x + atPoint u v y :=
  total_append u v _ _

@[simp] theorem at_times (u v : R) (x : Terms d) (y : Terms e) :
    atPoint u v (x.times y) = atPoint u v x * atPoint u v y :=
  total_product u v _ _

@[simp] theorem at_scale (u v : R) (x : Terms d) (k : ℕ) :
    atPoint u v (x.scale k) = k * atPoint u v x := by
  simp [scale,mul_comm]

end Terms

end ThreeIndicators
