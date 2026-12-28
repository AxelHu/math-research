module
public import CommutingLifts.CommonGraphsConstraints

/-!
# Local tests on a graph with three independent centres
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] {G : Net V}
variable {s t : Finset V} {u v w : V} {k : ℕ}

variable {a b c : V}
/-- Contribution of a centre with opposite degrees summing to d, to
the number of edges leaving exactly two edges after deletion. -/
def contribution (G : Net V) (s : Finset V) (a : V) (d : ℕ) :=
  ∑ x ∈ G.nb s a, if 1 + G.degree s x = d then 1 else 0

namespace Three
variable (p : G.Three s a b c)
include p

theorem count' : G.size s = (G.nb s a).card + ((G.nb s b).card + (G.nb s c).card) := p.count

theorem side {x : V} (h : x ∈ s) (hx : x ∉ ({a,b,c} : Finset V)) :
    G.degree s x = (if x ∈ G.nb s a then 1 else 0) +
      ((if x ∈ G.nb s b then 1 else 0) + (if x ∈ G.nb s c then 1 else 0)) := by
  rw [degree,p.basis.other_side h hx]
  have e := sum_boole (R:=ℕ) (fun y => x ∈ G.nb s y) ({a,b,c} : Finset V)
  simpa only [Nat.cast_id,sum_insert (by simp [p.ab,p.ac] : a ∉ ({b,c} : Finset V)),
    sum_insert (by simp [p.bc] : b ∉ ({c} : Finset V)),sum_singleton] using e.symm

theorem outside {x : V} (h : x ∈ G.nb s a) : x ∉ ({a,b,c} : Finset V) :=
  p.basis.outside (by simp) h

theorem among {x : V} (h : x ∈ G.nb s a) :
    G.degree s x = 1 + ((if x ∈ G.nb s b then 1 else 0) +
      (if x ∈ G.nb s c then 1 else 0)) := by
  rw [p.side (G.nb_sub h) (p.outside h),ite_eq_left h]

theorem low {x : V} (h : x ∈ s) (hx : x ∉ ({a,b,c} : Finset V)) : G.degree s x ≤ 3 := by
  simpa [p.ab,p.ac,p.bc] using p.basis.degree_bound h hx

theorem marked_eq : G.marked s 2 =
    G.contribution s a ((G.nb s b).card + (G.nb s c).card) +
      (G.contribution s b ((G.nb s c).card + (G.nb s a).card) +
       G.contribution s c ((G.nb s a).card + (G.nb s b).card)) := by
  rw [p.basis.marked,sum_insert (by simp [p.ab,p.ac]),
    sum_insert (by simp [p.bc]),sum_singleton,p.count]
  simp only [contribution,degree]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    exact if_congr (by omega) rfl rfl
  congr 1 <;> refine sum_congr rfl fun x _ => if_congr (by omega) rfl rfl

theorem expensive {d : ℕ} (hd : 5 ≤ d) : G.contribution s a d = 0 := by
  apply sum_eq_zero
  intro x hx
  have := p.low (G.nb_sub hx) (p.outside hx)
  exact ite_eq_right (by omega)

theorem no_common {x : V} (hx : x ∈ s) (hu : x ∉ ({a,b,c} : Finset V))
    (hd : Disjoint (G.nb s a) (G.nb s b)) : G.degree s x ≤ 2 := by
  have h : x ∈ G.nb s a → x ∉ G.nb s b := fun h => Finset.disjoint_left.mp hd h
  rw [p.side hx hu]
  by_cases ha : x ∈ G.nb s a
  · simp only [ite_eq_left ha,ite_eq_right (h ha),zero_add]
    split <;> omega
  simp only [ite_eq_right ha,zero_add]
  split_ifs <;> omega

theorem cheap {d : ℕ} (hd : 4 ≤ d) (h : Disjoint (G.nb s a) (G.nb s b)) :
    G.contribution s a d = 0 := by
  apply sum_eq_zero
  intro x hx
  have := p.no_common (G.nb_sub hx) (p.outside hx) h
  exact ite_eq_right (by omega)

theorem lone {d : ℕ} (hab : Disjoint (G.nb s a) (G.nb s b))
    (hac : Disjoint (G.nb s a) (G.nb s c)) :
    G.contribution s a d = if 2=d then (G.nb s a).card else 0 := by
  have he (x : V) (hx : x ∈ G.nb s a) : G.degree s x = 1 := by
    simp [p.among hx,Finset.disjoint_left.mp hab hx,Finset.disjoint_left.mp hac hx]
  rw [contribution]
  calc
    _ = ∑ _x ∈ G.nb s a, if 2=d then 1 else 0 :=
      sum_congr rfl fun x hx => by rw [he x hx]
    _ = _ := by rw [sum_ite_irrel]; simp

theorem leaf_bound {d : ℕ} (u : ℕ)
    (h : ∀ x ∈ s, x ∉ ({a,b,c} : Finset V) → G.degree s x ≤ u)
    (hu : d + u < G.size s)
    (ha : d < (G.nb s b).card + (G.nb s c).card)
    (hb : d < (G.nb s a).card + (G.nb s c).card)
    (hc : d < (G.nb s a).card + (G.nb s b).card) : G.removed s d = 0 := by
  rw [sum_removed]
  refine sum_eq_zero fun x hx => ite_eq_right ?_
  rw [degree_test hx,p.count']
  by_cases e : x ∈ ({a,b,c} : Finset V)
  · simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl <;> unfold degree <;> omega
  rw [p.count'] at hu
  have := h x hx e
  omega

end Three

end Net

end CommonGraphs

end
end CommutingLifts
