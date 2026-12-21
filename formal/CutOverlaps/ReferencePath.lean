import CutOverlaps.ReferenceLabels

noncomputable section

/-! The pseudo-distance between two spellings is
the distance between their absolute observations.
The dyadic charge therefore uses the correct Euclidean
distance even if neither observable is injective. -/

open Finset
namespace CutOverlaps.Dictionary.Reference
open Transfer

variable {E L J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law E) (M : E → L) (Y : E → V) (a : Dyadic V J)

theorem budget (i : Fin p.size) (S : Finset ℕ) :
    ∑ k ∈ S, loss p M Y a (p.value i) k ≤ 2*a.D*price p M Y (p.value i) := by
  letI : PseudoMetricSpace E := PseudoMetricSpace.induced Y inferInstance
  let b : Dyadic E (L × J) := {
    cell := label M Y a
    D := a.D
    nn := a.nn
    finer := finer M Y a
    small := small M Y a }
  have h : ∀ n x y, (M x,Y x) = (M y,Y y) → b.cell n x = b.cell n y := by
    intro n x y eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    exact Prod.ext e (congrArg (a.cell n) f)
  refine le_trans ?_ (b.labelled p i M (fun y => (M y,Y y)) (fun _ _ eq =>
    congrArg Prod.fst eq) h S)
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (2:ℝ)^k)
  exact Cell.distance p (label M Y a k) Y (Y (p.value i)) i

theorem from_parent (k : ℕ) (i : Fin p.size) (z : E)
    (eq : label M Y a k z = label M Y a k (p.value i)) :
    (2:ℝ)^k * dist (Y z) (point p M Y a k (p.value i)) ≤ a.D := by
  refine (mul_le_mul_of_nonneg_left (Cell.distance p (label M Y a k) Y (Y z) i)
    (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [←Transfer.average_mul]
  exact (Cell.compare p _ i _ (fun _ => a.D)
    (fun j hj => small M Y a k _ _ (eq.trans hj.symm))).trans_eq
      (Cell.constant p _ i a.D)

theorem ceiling (i : Fin p.size) (k : ℕ) : loss p M Y a (p.value i) k ≤ a.D :=
  from_parent p M Y a k i _ rfl

end CutOverlaps.Dictionary.Reference

/-! Deterministic budget for every spelling, including
its terminal and initial increments. No change of law
is needed in the unrestricted sum. -/

open Finset
namespace CutOverlaps.Dictionary.Reference
open Transfer

variable {E L J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Law E) (M : E → L) (Y : E → V) (a : Dyadic V J)

theorem pointwise (x : E) (k : ℕ) :
    motion p M Y a x k ≤ 2*loss p M Y a x k ^ 2 + loss p M Y a x (k+1) ^ 2 / 2 := by
  let z := Y x
  let u := path p M Y a x k
  let v := path p M Y a x (k+1)
  have h := mul_le_mul_of_nonneg_left (dist_triangle_left u v z)
    (by positivity : 0 ≤ (2:ℝ)^k)
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) dist_nonneg) h 2).trans ?_
  change (2^k * (dist z u + dist z v))^2 ≤
    2*((2:ℝ)^k*dist z u)^2 + ((2:ℝ)^(k+1)*dist z v)^2/2
  rw [pow_succ _ k]
  nlinarith only [sq_nonneg ((2:ℝ)^k*dist z u - 2^k*dist z v)]

theorem linear (i : Fin p.size) (k : ℕ) :
    motion p M Y a (p.value i) k ≤ 2*a.D*loss p M Y a (p.value i) k +
      a.D/2*loss p M Y a (p.value i) (k+1) := by
  have h (j : ℕ) := mul_le_mul_of_nonneg_right (ceiling p M Y a i j)
    (nonnegative p M Y a (p.value i) j)
  linarith only [h k,h (k+1),pointwise p M Y a (p.value i) k]

theorem energy (i : Fin p.size) (S : Finset ℕ) :
    ∑ k ∈ S, motion p M Y a (p.value i) k ≤
      5*a.D^2*price p M Y (p.value i) := by
  have u := budget p M Y a i S
  have v := budget p M Y a i (S.image Nat.succ)
  rw [sum_image (Nat.succ_injective.injOn)] at v
  refine (sum_le_sum fun k _ => linear p M Y a i k).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left u (mul_nonneg (by norm_num) a.nn))
    (mul_le_mul_of_nonneg_left v (div_nonneg a.nn (by norm_num)))).trans_eq ?_
  ring

theorem spelling (i : Fin p.size) (S : Finset ℕ) :
    ∑ k ∈ S, motion p M Y a (p.value i) k ≤ 5*a.D^2*bits (p.weight i) :=
  (energy p M Y a i S).trans (mul_le_mul_of_nonneg_left (priced p M Y i)
    (by positivity))

end CutOverlaps.Dictionary.Reference
