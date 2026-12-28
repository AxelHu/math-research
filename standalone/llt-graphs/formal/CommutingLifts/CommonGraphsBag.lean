module
public import CommutingLifts.CommonGraphsNet
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite positive measures on graphs and scalar observations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

structure Bag (V : Type) (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] where
  I : Type
  finite : Fintype I
  graph : I → Net V
  weight : I → R
  pos : ∀ i, 0 < weight i

attribute [instance] Bag.finite

abbrev Stat (V : Type) := Net V → ℕ

namespace Bag
variable {P Q : Bag V R} {f g : Stat V}

def mass (P : Bag V R) (f : Stat V) :=
  ∑ i : P.I, P.weight i * (f (P.graph i) : R)

def Same (P Q : Bag V R) (f : Stat V) := P.mass f = Q.mass f

theorem mass_add (P : Bag V R) (f g : Stat V) :
    P.mass (fun H => f H + g H) = P.mass f + P.mass g := by
  simp [mass,mul_add,sum_add_distrib]

theorem mass_scale (P : Bag V R) (k : ℕ) (f : Stat V) :
    P.mass (fun H => k * f H) = k * P.mass f := by
  simp only [mass,Nat.cast_mul,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem mass_total (P : Bag V R) {ι : Type*} (s : Finset ι) (F : ι → Stat V) :
    P.mass (fun H => ∑ i ∈ s, F i H) = ∑ i ∈ s, P.mass (F i) := by
  simp only [mass,Nat.cast_sum,mul_sum]
  rw [sum_comm]

theorem congr_mass (h : ∀ i, f (P.graph i) = g (P.graph i)) :
    P.mass f = P.mass g :=
  sum_congr rfl fun i _ => by rw [h i]

theorem mono_mass (h : ∀ i, f (P.graph i) ≤ g (P.graph i)) :
    P.mass f ≤ P.mass g := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.pos i).le
  exact Nat.cast_le.mpr (h _)

theorem pointwise (h : ∀ i, f (P.graph i) ≤ g (P.graph i))
    (e : P.mass f = P.mass g) (i : P.I) : f (P.graph i) = g (P.graph i) := by
  have he := (Finset.sum_eq_sum_iff_of_le (s:=univ)
    (f:=fun i => P.weight i * (f (P.graph i) : R))
    (g:=fun i => P.weight i * (g (P.graph i) : R))
    (fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (P.pos i).le)).mp e
  exact Nat.cast_injective (R:=R)
    (mul_left_cancel₀ (P.pos i).ne' (he i (mem_univ _)))

theorem Same.plus (hf : P.Same Q f) (hg : P.Same Q g) :
    P.Same Q (fun H => f H + g H) := by rw [Same,mass_add,mass_add,hf,hg]

theorem Same.scale (h : P.Same Q f) (k : ℕ) : P.Same Q (fun H => k * f H) := by
  rw [Same,mass_scale,mass_scale,h]

theorem Same.sub_left (h : P.Same Q (fun H => f H + g H)) (hf : P.Same Q f) :
    P.Same Q g := by
  rw [Same,mass_add,mass_add,hf] at h
  exact add_left_cancel h

theorem same_total {ι : Type*} (s : Finset ι) (F : ι → Stat V)
    (h : ∀ i ∈ s, P.Same Q (F i)) : P.Same Q (fun H => ∑ i ∈ s, F i H) := by
  rw [Same,mass_total,mass_total]
  exact sum_congr rfl h

theorem Same.transport (h : P.Same Q f) (hp : ∀ i, f (P.graph i) = g (P.graph i))
    (hq : ∀ i, f (Q.graph i) = g (Q.graph i)) : P.Same Q g := by
  rw [Same,← congr_mass hp,← congr_mass hq]
  exact h

theorem Same.lock (hf : P.Same Q f) (hg : P.Same Q g)
    (hp : ∀ i, f (P.graph i) ≤ g (P.graph i))
    (hq : ∀ i, f (Q.graph i) = g (Q.graph i)) (i : P.I) :
    f (P.graph i) = g (P.graph i) := by
  apply pointwise hp _ i
  rw [hf,hg,congr_mass hq]

end Bag

end Net

end CommonGraphs

end
end CommutingLifts
