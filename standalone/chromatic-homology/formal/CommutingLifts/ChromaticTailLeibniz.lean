module
public import CommutingLifts.ChromaticTailSlots

/-!
# From the Jacobi relations to symmetry, invariance and the Leibniz rule
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

variable {R B A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
variable {P : Slots B R} {V : Conditions P M}

namespace Current

variable (F : Current V A)

def variation : A →ₗ[R] A →ₗ[R] (B → M) :=
  F.val - (LinearMap.mul R A).compr₂ (F.val.flip 1)

lemma variation_apply (a b : A) (i : B) :
    F.variation a b i = F.val a b i - F.val (a*b) 1 i := rfl

lemma vanishes (a : A) (i : B) : F.variation a 1 i = 0 := by
  rw [variation_apply, mul_one, sub_self]

variable {i j k : B}

lemma difference_jacobi (h : P.tri i j k) (a b c : A) :
    F.variation a (b*c) (P.rev j) = F.variation (a*b) c i + F.variation (c*a) b k := by
  have h₁ := F.jac h a b c
  have h₂ := F.jac h (a*b*c) 1 1
  simp only [mul_one, one_mul] at h₂
  rw [variation_apply, variation_apply, variation_apply, F.skew, F.skew,
    ← mul_assoc, show c*a*b = a*b*c by ring]
  calc
    _ = (F.val (a*b) c i + F.val (b*c) a j + F.val (c*a) b k) -
        (F.val (a*b*c) 1 i + F.val 1 (a*b*c) j + F.val (a*b*c) 1 k) +
        (-F.val (b*c) a j - -F.val 1 (a*b*c) j) := by rw [h₁, h₂]; abel
    _ = _ := by abel

lemma first (h : P.tri i j k) (a b : A) :
    F.variation a b (P.rev j) = F.variation a b i := by
  simpa only [one_mul, mul_one, vanishes, add_zero] using F.difference_jacobi h a 1 b

lemma third (h : P.tri i j k) (a b : A) :
    F.variation a b (P.rev j) = F.variation a b k := by
  simpa only [one_mul, mul_one, vanishes, zero_add] using F.difference_jacobi h a b 1

lemma invariant (h : P.tri i j k) (a b : A) :
    F.variation a b i = F.variation a b j := by
  exact (F.third (P.rot h) a b).symm.trans (F.first (P.rot h) a b)

lemma reverse_at (h : P.tri i j k) (a b : A) :
    F.variation a b (P.rev i) = F.variation a b i :=
  (F.third (P.rot (P.rot h)) a b).trans (F.invariant h a b).symm

lemma reverse (i : B) (a b : A) :
    F.variation a b (P.rev i) = F.variation a b i := by
  rcases P.covers i with ⟨j, k, h⟩ | ⟨j, k, h⟩
  · exact F.reverse_at h a b
  · simpa only [P.inv i] using (F.reverse_at h a b).symm

lemma product_at (h : P.tri i j k) (a b c : A) :
    F.variation a (b*c) i = F.variation (a*b) c i + F.variation (a*c) b i := by
  rw [← F.first h, difference_jacobi _ h, F.invariant (P.rot (P.rot h)), mul_comm c a]

lemma product_rule (a b c : A) (i : B) :
    F.variation a (b*c) i = F.variation (a*b) c i + F.variation (a*c) b i := by
  rcases P.covers i with ⟨j, k, h⟩ | ⟨j, k, h⟩
  · exact F.product_at h a b c
  · simpa only [F.reverse] using F.product_at h a b c

def forms : Forms V A where
  val := F.variation
  mem a b := V.allowed.sub_mem (F.mem a b) (F.mem _ _)
  symm := F.reverse
  invariant := F.invariant
  leibniz := F.product_rule

end Current

end ChromaticTail

end
end CommutingLifts
