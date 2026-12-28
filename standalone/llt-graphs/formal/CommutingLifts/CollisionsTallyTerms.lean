module
public import CommutingLifts.CollisionsTally

/-!
# Disjoint products and the elementary chains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset
open scoped Classical

namespace Four

variable {I R V W : Type*} [LinearOrder I] [Fintype I] [CommRing R] [Fintype V] [Fintype W]
    {m n : ℕ} (x : I → R)


def tallyMap : ((V → I) → R) →ₗ[R] R where
  toFun := tally x
  map_add' := by intros; simp [tally,mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [tally,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [LinearOrder I] in
theorem tally_add (w v : (V → I) → R) :
    tally x (fun u => w u + v u) = tally x w + tally x v :=
  map_add (tallyMap x) w v

omit [LinearOrder I] in
theorem tally_mul (a : R) (w : (V → I) → R) :
    tally x (fun u => a * w u) = a * tally x w :=
  map_smul (tallyMap x) a w

omit [LinearOrder I] in
theorem drop_first (w : (Fin m → I) → R) :
    tally x (fun u : Fin (m+1) → I => w (u ∘ Fin.succ)) = first x * tally x w := by
  have he (i : I) (u : Fin m → I) :
      (Fin.cons (α := fun _ : Fin (m+1) => I) i u) ∘ Fin.succ = u :=
    funext fun j => Fin.cons_succ _ _ _
  rw [cons,first,sum_mul]
  simp only [he]

omit [LinearOrder I] in
theorem unweighted (m : ℕ) :
    tally x (fun _ : Fin m → I => 1) = first x ^ m := by
  induction m with
  | zero => rw [empty,pow_zero]
  | succ m ih =>
    exact (drop_first x (fun _ : Fin m → I => 1)).trans (by rw [ih,pow_succ'])

omit [LinearOrder I] in
theorem join (a b : I → I → R) :
    tally x (fun u : Fin 4 → I => a (u 0) (u 1) * b (u 2) (u 3)) =
      tally x (fun u : Fin 2 → I => a (u 0) (u 1)) *
      tally x (fun u : Fin 2 → I => b (u 0) (u 1)) := by
  rw [four x (fun i j k l => a i j * b k l),two,two,mul_comm]
  simp only [Finset.mul_sum,sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [LinearOrder I] in
theorem drop_last (a : I → I → I → R) :
    tally x (fun u : Fin 4 → I => a (u 0) (u 1) (u 2)) =
      first x * tally x (fun u : Fin 3 → I => a (u 0) (u 1) (u 2)) := by
  rw [four x (fun i j k _ => a i j k),three,first]
  simp only [Finset.mul_sum,sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [LinearOrder I] in
theorem triple_middle (a b : I → I → R) :
    tally x (fun u : Fin 3 → I => a (u 0) (u 1) * b (u 1) (u 2)) =
      ∑ j, x j * (∑ i, x i * a i j) * ∑ k, x k * b j k := by
  rw [three x (fun i j k => a i j * b j k)]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem tally_second :
    tally x (fun u : Fin 2 → I => inversion (u 0) (u 1)) = second x := by
  rw [two,second]
  exact reverse x

theorem tally_third :
    tally x (fun u : Fin 3 → I => inversion (u 0) (u 1) * inversion (u 1) (u 2)) =
      third x :=
  triple_middle x inversion inversion

def fourth : R := tally x (fun u : Fin 4 → I =>
  inversion (u 0) (u 1) * inversion (u 1) (u 2) * inversion (u 2) (u 3))

theorem tally_edge (q : R) :
    tally x (fun u : Fin 2 → I => weight q (u 0) (u 1)) = edge x q := by
  rw [two,edge]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tally_path (q : R) :
    tally x (fun u : Fin 3 → I => weight q (u 0) (u 1) * weight q (u 1) (u 2)) =
      path x q :=
  triple_middle x (weight q) (weight q)

end Four

end Collisions

end
end CommutingLifts
