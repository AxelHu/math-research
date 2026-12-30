module
public import CommutingLifts.Walk

/-!
# Summation of the middle index and the trace boundary
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

open Shape Sign

variable (d : Shape) (A B C D E F : Matrix I I K) (s u : Sign)

def close (M : Matrix I I K) :=
  ∑ x ∈ pairs I s, ∑ z ∈ pairs I u,
    M x.1 z.1 * C z.1 (lastPair d x).1 * (D * E) x.2 z.2 * F z.2 (lastPair d x).2

theorem walk_sum :
    walk d A B C D E F s lt u + walk d A B C D E F s eq u + walk d A B C D E F s gt u =
    close d C D E F s u (A * B) := by
  unfold walk close
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.sum_comm (s := pairs I eq),
    Finset.sum_comm (s := pairs I gt),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [sum_three]
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ac_rfl

lemma close_add (M N : Matrix I I K) :
    close d C D E F s u (M+N) = close d C D E F s u M + close d C D E F s u N := by
  simp only [close,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

lemma close_zero : close d C D E F s u 0 = 0 := by simp [close]

/-- One ordered pair of distinct intermediate indices, one initial
index and one terminal index. -/
def carry {R : Type*} [CommRing R] (A B : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => ∑ y ∈ pairs I lt, A i y.1 * B y.1 j * A i y.2 * B y.2 j

def sqEntries {R : Type*} [CommRing R] (A : Matrix I I R) : Matrix I I R := Matrix.of fun i j => (A i j)^2

lemma walk_carry : walk T A B C A B C eq lt eq = trace (carry A B * sqEntries C) := by
  unfold walk
  rw [sum_eq,Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,sum_eq,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [carry,Matrix.of_apply,sqEntries,Finset.sum_mul,weight,lastPair,sq]
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

end
end CommutingLifts
