module
public import CommutingLifts.EndpointFusionDifferences

/-!
# Growing ordered switch partitions for the unshifted difference operator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Differences

variable {R : Type*} [CommRing R]

def ordinary : ℕ → (ℕ → R) → ℕ → R
  | 0, f, u => f u
  | n+1, f, u => ordinary n f (u+1) - ordinary n f u

/-- The first branch opens a new class. In the remaining branches
the next switch enters the i-th existing class, ordered by first use. -/
def partitions (q : R) : ℕ → (ℕ → R) → ℕ → R
  | 0, f, j => f j
  | n+1, f, j => partitions q n f (j+1) +
      ∑ i ∈ range j, (q-1) * q^i * partitions q n f j

theorem linear (n : ℕ) (a : R) (f g : ℕ → R) (u : ℕ) :
    ordinary n (fun x => f x + a * g x) u =
      ordinary n f u + a * ordinary n g u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [ordinary, ih, ih, ordinary, ordinary]
    ring

theorem move (n : ℕ) (f : ℕ → R) (u : ℕ) :
    ordinary (n+1) f u = ordinary n (fun v => f (v+1)-f v) u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [ordinary, ih, ih]
    rfl

theorem join (q : R) (j : ℕ) (f : ℕ → R) (u : ℕ) :
    delta q j f (u+1) - delta q j f u =
      delta q (j+1) f u + (q^j-1) * delta q j f u := by
  conv_rhs => rw [delta]
  ring

theorem expansion (q : R) (n j : ℕ) (f : ℕ → R) (u : ℕ) :
    ordinary n (delta q j f) u =
      partitions q n (fun i => delta q i f u) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have he : (fun x => delta q j f (x+1) - delta q j f x) =
        (fun x => delta q (j+1) f x + (q^j-1)*delta q j f x) :=
      funext (join q j f)
    rw [move, he, linear, ih, ih, partitions, ← sum_mul, ← mul_sum, mul_geom_sum]

theorem unshifted (q : R) (n : ℕ) (f : ℕ → R) (u : ℕ) :
    ordinary n f u = partitions q n (fun i => delta q i f u) 0 :=
  expansion q n 0 f u

end Differences

end EndpointFusion

end
end CommutingLifts
