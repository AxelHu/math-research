module
public import CommutingLifts.ThreeLaneTranslate

/-!
# Lexicographic lowering in a tower of prefix rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

namespace Step

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The coefficient ideal for a fixed suffix monomial w with lower
suffixes spanning L. The span is stable by the prefix ring. -/
def suffix (g : S →+* T) (w : T) (L : AddSubgroup T)
    (hs : ∀ c : S, ∀ y ∈ L, g c * y ∈ L) : Ideal S where
  carrier := {a | g a * w ∈ L}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change g (a+b) * w ∈ L
    rw [map_add, add_mul]
    exact L.add_mem ha hb
  smul_mem' := by
    intro a c hc
    change g (a*c) * w ∈ L
    rw [map_mul, mul_assoc]
    exact hs a _ hc

/-- At equal suffix the new exponent ranges strictly below k. At lower
suffixes every polynomial in the new variable was already allowed in L.
The three rings need not inject into one another. -/
theorem lower_iff (f : R →+* S) (x : S) (k : ℕ) (g : S →+* T) (w : T)
    (L : AddSubgroup T) (hs : ∀ c : S, ∀ y ∈ L, g c * y ∈ L) (a : R) :
    let q := Ideal.Quotient.mk (suffix g w L hs)
    a ∈ lead (q.comp f) (q x) k ↔
      ∃ b : ℕ → R, g (f a) * (g x)^k * w -
        (∑ i ∈ range k, g (f (b i)) * (g x)^i * w) ∈ L := by
  dsimp only
  apply exists_congr
  intro b
  simp only [RingHom.comp_apply, ← map_pow, ← map_mul, ← map_sum, Ideal.Quotient.eq]
  change g (f a * x^k - ∑ i ∈ range k, f (b i) * x^i) * w ∈ L ↔ _
  rw [map_sub, map_sum, sub_mul, sum_mul]

end Step

end ThreeLane

end
end CommutingLifts
