module
public import CommutingLifts.Close
public import Mathlib.Algebra.CharP.Reduced

/-!
# Naturality of the carry and Frobenius
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

omit [LinearOrder I] [Fintype I] in
lemma map_sq (A : Matrix I I R) : (sqEntries A).map f = sqEntries (A.map f) := by
  ext i j
  simp only [sqEntries,Matrix.map_apply,of_apply,map_pow]

lemma map_carry (A B : Matrix I I R) :
    (carry A B).map f = carry (A.map f) (B.map f) := by
  ext i j
  simp only [carry,Matrix.map_apply,of_apply,map_sum,map_mul]

variable [CharP K 2]

omit [LinearOrder I] [Fintype I] in
lemma sq_map (A : Matrix I I K) : sqEntries A = A.map (frobenius K 2) := rfl

omit [LinearOrder I] [Fintype I] in
lemma sq_injective [IsReduced K] {A B : Matrix I I K} (h : sqEntries A = sqEntries B) : A = B :=
  Matrix.map_injective (frobenius_inj K 2) h

omit [LinearOrder I] in
lemma sq_mul (A B : Matrix I I K) : sqEntries (A * B) = sqEntries A * sqEntries B := by
  rw [sq_map,Matrix.map_mul,sq_map,sq_map]

omit [LinearOrder I] in
lemma sq_commute [IsReduced K] {A B : Matrix I I K} :
    Commute (sqEntries A) (sqEntries B) ↔ Commute A B := by
  change sqEntries A * sqEntries B = sqEntries B * sqEntries A ↔ A * B = B * A
  rw [← sq_mul,← sq_mul]
  exact ⟨sq_injective,congrArg sqEntries⟩

omit [LinearOrder I] in
lemma sq_trace (A : Matrix I I K) :
    trace (sqEntries A) = frobenius K 2 (trace A) := by
  simp only [sq_map,Matrix.trace,diag_apply,map_sum,Matrix.map_apply]

lemma sq_carry (A B : Matrix I I K) :
    carry (sqEntries A) (sqEntries B) = sqEntries (carry A B) := by
  rw [sq_map,sq_map,← map_carry,← sq_map]

end
end CommutingLifts
