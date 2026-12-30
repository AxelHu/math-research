module
public import CommutingLifts.MatroidTestsPullback

/-!
# Weak order injections on the top groups for arbitrary triangular systems
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Coordinate Chains Matrix

namespace Flats

variable {s d : ℕ} {K I : Type*} [Field K] [LinearOrder I] [Fintype I]
    {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]
    (S : Slice K s d) (A : System K s I)
    (F : Flats s d P) (G : Flats s d Q)

def topCell (P : Type*) [SemilatticeInf P] [OrderTop P] : Cell P 1 :=
  ⟨[⊤], rfl, by simp, by simp⟩

theorem only_cell (a : Cell P 1) : a = topCell P := by
  rcases a with ⟨l,hl⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl.1
  have he := hl.2.2
  rw [List.mem_singleton] at he
  subst a
  rfl

theorem at_top (x : (G.diagram S A).Vec 1) (i : I) :
    F.pull S A G 1 x ⟨topCell P,i⟩ = x ⟨topCell Q,i⟩ := by
  have he := F.pull_good S A G x [⊤] (topCell P).prop
  rw [List.map_cons, F.project_top, List.map_nil,
    (F.diagram S A).read_good _ [⊤] (topCell P).prop,
    (G.diagram S A).read_good _ [⊤] (topCell Q).prop] at he
  change S.matrix A (F.label ⊤) ⊥ bot_le *ᵥ
    (fun j : I => F.pull S A G 1 x ⟨topCell P,j⟩) =
    S.matrix A (G.label ⊤) ⊥ bot_le *ᵥ (fun j : I => x ⟨topCell Q,j⟩) at he
  rw [F.top,G.top] at he
  exact congrFun (S.injective A ⊤ ⊥ bot_le he) i

theorem at_origin (x : (G.diagram S A).Vec 1)
    (h : F.pull S A G 1 x ∈ (flag (F.diagram S A).complex).J d 1) :
    x ∈ (flag (G.diagram S A).complex).J d 1 := by
  rintro ⟨l,i⟩
  have hl := only_cell l
  subst l
  change specialize d (x ⟨topCell Q,i⟩) = 0
  rw [← F.at_top S A G x i]
  exact h ⟨topCell P,i⟩

variable [Fintype P] [Fintype Q]

/-- A top class can vanish after pullback only if it was already a boundary. -/
theorem reflects (h : F.Stronger G)
    (x : (G.diagram S A).Vec (d+1)) (y : (F.diagram S A).Vec d)
    (he : F.pull S A G (d+1) x = (F.diagram S A).boundary d y) :
    ∃ v, x = (G.diagram S A).boundary d v := by
  have hz : (G.diagram S A).boundary (d+1) x = 0 := by
    apply (G.diagram S A).ext
    intro l hl
    have := G.chains_end hl
    omega
  exact (F.comparison S A G h).reflects (flag _) (flag _) (fun _ _ => rfl)
    (fun k j => linear_preserves (F.pull S A G j) k) (G.kill S A) (F.kill S A)
    (F.at_origin S A G) x hz y he

end Flats

end MatroidTests

end
end CommutingLifts
