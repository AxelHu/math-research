import MovingExceptions.QuadraticBasis
import MovingExceptions.FreeCoordinate

/-! The full quadratic basis in ten variables. Separate the constant
and eight first letters from the two letters allowed to rotate. -/
noncomputable section
namespace MovingExceptions.ThreeRows
open Module Set MeasureTheory MovingExceptions.Quadratics
open scoped ENNReal

abbrev I := (Fin 8) ⊕ (Fin 2)
abbrev X := I → ℝ
abbrev A := Option (Fin 8)
abbrev Term := Sym2 A ⊕ (Fin 2 × A) ⊕ Fin 3
abbrev Rows := Fin 3 → Term → ℝ

def base : A → Option I := Option.map Sum.inl
def side (j : Fin 2) : Option I := some (.inr j)
def mixed (i : Fin 2) (a : A) : Term := .inr (.inl (i,a))
def endTerm (i : Fin 3) : Term := .inr (.inr i)

def word : Term → Sym2 (Option I)
  | .inl p => Sym2.map base p
  | .inr (.inl (i,a)) => s(side i,base a)
  | .inr (.inr j) => ![s(side 0,side 0),s(side 0,side 1),s(side 1,side 1)] j

theorem letters (x : Option I) : (∃ a, x = base a) ∨ (∃ i, x = side i) := by
  rcases x with _|a|i
  · exact .inl ⟨none,rfl⟩
  · exact .inl ⟨some a,rfl⟩
  · exact .inr ⟨i,rfl⟩

theorem word_bijective : Function.Bijective word := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp [Term,A,I,Sym2.card]; decide⟩
  intro z
  induction z using Sym2.inductionOn with
  | _ x y =>
    rcases letters x with ⟨a,rfl⟩|⟨i,rfl⟩ <;> rcases letters y with ⟨b,rfl⟩|⟨j,rfl⟩
    · exact ⟨.inl s(a,b),rfl⟩
    · exact ⟨mixed j a,Sym2.eq_swap⟩
    · exact ⟨mixed i b,rfl⟩
    · fin_cases i <;> fin_cases j
      · exact ⟨endTerm 0,rfl⟩
      · exact ⟨endTerm 1,rfl⟩
      · exact ⟨endTerm 1,Sym2.eq_swap⟩
      · exact ⟨endTerm 2,rfl⟩

def term (j : Term) := mon counts (word j)

theorem basis : LinearIndependent ℝ term ∧ Function.Surjective word :=
  ⟨independent.comp word word_bijective.1,word_bijective.2⟩

def observe (r : Rows) (x : X) (i : Fin 3) : ℝ := ∑ j, r i j * term j x

theorem ambient : finrank ℝ Rows = 198 := by
  simp [Rows,Term,A,Sym2.card,finrank_pi_fintype]
  decide

theorem smooth (j : Term) : ContDiff ℝ 1 (term j) := by
  unfold term mon
  fun_prop

end MovingExceptions.ThreeRows
