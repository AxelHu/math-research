module
public import CommutingLifts.Square

/-!
# Matrix triples, the trace pairing and the commutation equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [CommRing K] [Fintype I] [LinearOrder I]

abbrev Triple (I K : Type*) :=
  Matrix I I K × Matrix I I K × Matrix I I K

/-- The components are in cyclic order (12,20,01). -/
def IsCommuting {R : Type*} [CommRing R] (A : Triple I R) : Prop :=
  Commute A.2.1 A.2.2 ∧ Commute A.2.2 A.1 ∧ Commute A.1 A.2.1

def pair (U V : Triple I K) : K :=
  trace (U.1 * V.1) + trace (U.2.1 * V.2.1) + trace (U.2.2 * V.2.2)

def sqTriple (A : Triple I K) : Triple I K :=
  (sqEntries A.1,sqEntries A.2.1,sqEntries A.2.2)

/-- The derivative of commutation in characteristic two. -/
def delta (A B X Y : Matrix I I K) := A * Y + Y * A + X * B + B * X

def tangent (A X : Triple I K) : Triple I K :=
  (delta A.2.1 A.2.2 X.2.1 X.2.2,
   delta A.2.2 A.1 X.2.2 X.1,
   delta A.1 A.2.1 X.1 X.2.1)

def defect (A B : Matrix I I K) := carry A B + carry B A

def obstruction (A : Triple I K) : Triple I K :=
  (defect A.2.1 A.2.2,defect A.2.2 A.1,defect A.1 A.2.1)

omit [Fintype I] [LinearOrder I] in
lemma exists_sq_entries {A : Matrix I I K} (h : ∀ i j, IsSquare (A i j)) :
    ∃ B, sqEntries B = A := by
  choose b hb using h
  exact ⟨Matrix.of b, by ext i j; simp only [sqEntries,of_apply,sq,← hb]⟩

lemma sq_defect [CharP K 2] (A B : Matrix I I K) :
    defect (sqEntries A) (sqEntries B) = sqEntries (defect A B) := by
  simp only [defect,sq_carry]
  rw [sq_map (carry A B + _),Matrix.map_add _ (map_add _),← sq_map,← sq_map]

omit [LinearOrder I] [Fintype I] in
lemma matrix_twice [CharP K 2] (A : Matrix I I K) : A + A = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

omit [LinearOrder I] [Fintype I] in
lemma sum_of_eq [CharP K 2] {A B : Matrix I I K} (h : A = B) : A + B = 0 := by
  rw [h,matrix_twice]

end
end CommutingLifts
