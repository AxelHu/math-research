module
public import CommutingLifts.TraceIdentity
public import CommutingLifts.Dual
public import CommutingLifts.Tangent
public import CommutingLifts.Square

/-!
# Solving the three simultaneous lifting equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

variable [CharP K 2]

omit [LinearOrder I] in
lemma square_commuting (A : Triple I K) :
    IsCommuting (sqTriple A) ↔ IsCommuting A := by
  simp only [IsCommuting,sqTriple,sq_commute]

lemma square_obstruction (A : Triple I K) :
    obstruction (sqTriple A) = sqTriple (obstruction A) := by
  simp only [obstruction,sqTriple,sq_defect]

omit [LinearOrder I] in
lemma square_pair (A B : Triple I K) :
    pair (sqTriple A) (sqTriple B) = frobenius K 2 (pair A B) := by
  simp only [pair,sqTriple,← sq_mul,sq_trace,map_add]

/-- No square roots of tangent vectors are needed, even over an
imperfect field. Square the pairing and use the identity on the twist. -/
theorem annihilates_kernel {A Z : Triple I K}
    (hA : IsCommuting A) (hZ : tangent (sqTriple A) Z = 0) :
    pair (obstruction A) Z = 0 := by
  have h := trace_identity ((square_commuting A).mpr hA) hZ
  rw [square_obstruction,square_pair] at h
  exact frobenius_inj K 2 (h.trans (map_zero _).symm)

theorem solve_obstruction {A : Triple I K} (hA : IsCommuting A) :
    ∃ Y, tangent (sqTriple A) Y = obstruction A :=
  solve_symmetric (linearPart (sqTriple A)) (tangent_symmetric _) (obstruction A)
    (fun _ hZ => annihilates_kernel hA hZ)

end
end CommutingLifts
