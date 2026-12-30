module

public import PhaseRigidity.Complete
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# A complete finite test and explicit failure witnesses

The two-step network measures length in pairs of edges. All thresholds
in this file count vertices of the original graph, including isolated
vertices. The number of edges need not be specified.
-/

namespace PhaseRigidity.Graph

open Matrix

variable {V F I : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {G : Graph V Fˣ}

theorem solves_iff_GL :
    G.Solves I ↔ ∃ A : V → Matrix.GeneralLinearGroup I F,
      ∀ x y a, G.edge x y a → (A x).val.transpose * (A y).val =
        (a : F) • (1 : Matrix I I F) := by
  constructor
  · rintro ⟨U,h⟩
    exact ⟨fun x => (h.unit x).unit,fun _ _ _ he => h.edge he⟩
  · rintro ⟨A,h⟩
    exact ⟨fun x => (A x).val,fun x => (A x).isUnit,fun x y a => h x y a⟩

variable [Fintype F]

/-- No positive size, precisely the positive even sizes, or all positive sizes. -/
theorem trichotomy (G : Graph V Fˣ) :
    (∀ k : ℕ, 0 < k → ¬ G.Solves (Fin k)) ∨
    (∀ k : ℕ, 0 < k → (G.Solves (Fin k) ↔ Even k)) ∨
    (∀ k : ℕ, 0 < k → G.Solves (Fin k)) := by
  by_cases h : G.Balanced
  · right
    by_cases ho : G.OddSquare
    · exact Or.inr (fun _ hk => (solves_fin_iff hk).mpr ⟨h,Or.inr ho⟩)
    · exact Or.inl (fun _ hk => by rw [solves_fin_iff hk]; simp [h,ho])
  exact Or.inl (fun _ hk he => h ((solves_fin_iff hk).mp he).1)

variable [Fintype V]

theorem fail_two_iff :
    ¬ G.Solves (Fin 2) ↔
      ∃ x n a, n < 2 * Fintype.card V ∧ G.pairs.Walk x x n a ∧ a ≠ 1 := by
  rw [solves_two_iff,Balanced,Network.consistent_iff_short]
  push Not
  rfl

theorem fail_one_iff (h : G.Solves (Fin 2)) :
    ¬ G.Solves (Fin 1) ↔
      ∃ x y n r a, n < Fintype.card V ∧ G.pairs.Walk x y n r ∧
        G.edge y x a ∧ ¬ IsSquare (a / r) := by
  have hb := solves_two_iff.mp h
  rw [solves_one_iff,scalar_iff,and_iff_right hb,hb.oddSquare_iff_short]
  push Not
  rfl

theorem rank_obstruction (h : ¬ G.Solves (Fin 2)) {U : V → Matrix I I F} {d : ℕ}
    (ha : G.Approx U d) : Fintype.card I ≤ 2 * (2 * Fintype.card V - 1) * d :=
  le_of_not_gt (fun hs => h (ha.two hs))

end PhaseRigidity.Graph
