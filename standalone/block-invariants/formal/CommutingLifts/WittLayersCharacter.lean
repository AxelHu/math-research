module
public import CommutingLifts.WittLayersTelescope
public import Mathlib.Tactic.Ring

/-!
# The equivariant numerator over all supports and all allowed Witt layers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Character
variable {R J : Type*} [CommRing R]

def box (x : R) (q : ℕ) : R := ∑ i ∈ range q, x ^ i
def num (t x : R) (q : ℕ) : R := (∑ i ∈ range (q-1), x ^ (i+1)) + t * x ^ q
def den (t x : R) (q : ℕ) : R := 1 - t^2 * x ^ q

theorem shift (x : R) (n : ℕ) : box x (n+1) = 1 + x * box x n := by
  unfold box
  rw [sum_range_succ', pow_zero, add_comm, mul_sum]
  simp only [pow_succ']

theorem ends (x : R) (n : ℕ) : box x n + x ^ n = box x (n+1) :=
  (sum_range_succ _ _).symm

theorem factor (t x : R) {q : ℕ} (hq : 0 < q) :
    (1+t) * num t x q + den t x q = (1+t*x) * box x q := by
  cases q with
  | zero => omega
  | succ n =>
    have h := shift x (n+1)
    rw [← ends] at h
    have he : ∑ i ∈ range n, x ^ (i+1) = box x (n+1) - 1 := by
      simp only [box, sum_range_succ' (fun i => x ^ i) n, pow_zero, add_sub_cancel_right]
    rw [num, Nat.succ_sub_one, he, den]
    calc
      _ = (box x (n+1) + t * (box x (n+1) + x ^ (n+1) - 1)) := by ring
      _ = _ := by rw [h]; ring

variable [Fintype J]

/-- The sum over all possible nonzero coordinate sets, with the empty set
retained on both sides of the primitive-vector subtraction. -/
def allSupports (t : R) (x : J → R) (q : J → ℕ) : R :=
  ∑ S ∈ (univ : Finset J).powerset,
    (1+t) ^ S.card * (∏ i ∈ S, num t (x i) (q i)) *
      ∏ i ∈ univ \ S, den t (x i) (q i)

theorem support_product (t : R) (x : J → R) (q : J → ℕ) (hq : ∀ i, 0 < q i) :
    allSupports t x q = (∏ i, (1 + t * x i)) * ∏ i, box (x i) (q i) := by
  rw [← prod_mul_distrib]
  calc
    _ = ∏ i, ((1+t) * num t (x i) (q i) + den t (x i) (q i)) := by
        rw [prod_add]
        apply Finset.sum_congr rfl
        intro s _
        rw [prod_mul_distrib, prod_const]
    _ = _ := Fintype.prod_congr _ _ fun i => factor t (x i) (hq i)

/-- The ratio of the common homology factor to the full denominator is
unchanged by permuting the eigenvalues. -/
theorem primitive (t : R) (x y : J → R) (q r : J → ℕ) (hq : ∀ i, 0 < q i)
    (hr : ∀ i, 0 < r i) (σ : Equiv.Perm J) (hσ : ∀ i, y i = x (σ i)) :
    allSupports t x q - allSupports t y r =
      (∏ i, (1 + t * x i)) * ((∏ i, box (x i) (q i)) - ∏ i, box (y i) (r i)) := by
  rw [support_product t x q hq, support_product t y r hr,
    Fintype.prod_equiv σ (fun i => 1 + t * y i) (fun i => 1 + t * x i)
      (fun i => by rw [hσ]), mul_sub]

theorem denominator (t : R) (x : J → R) (q : J → ℕ)
    (σ : Equiv.Perm J) (hσ : ∀ i, x i ^ q i = x (σ i)) :
    (∏ i, den t (x i) (q i)) = ∏ i, (1 - t^2 * x i) :=
  Fintype.prod_equiv σ _ _ (fun i => by rw [den, hσ])

theorem at_identity (t : R) (q : J → ℕ) (hq : ∀ i, 0 < q i) :
    allSupports t (fun _ => 1) q = (1+t) ^ Fintype.card J * ∏ i, (q i : R) := by
  rw [support_product t _ q hq]
  simp [box]

end Character

end WittLayers

end
end CommutingLifts
