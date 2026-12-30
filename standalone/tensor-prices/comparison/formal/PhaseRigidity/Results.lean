module

public import PhaseRigidity.Lift
public import PhaseRigidity.IntegralBasis

@[expose] public section

/-!
# Exact results for two quadratic phases

`projective_iff` gives the full classification, with circuit components
specified only for the source code. `two_copy_criterion` includes the
explicit nonzero one-copy catalyst. The remaining two theorems expose
short negative witnesses. Walk lengths count pairs of consecutive edges.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
variable (M : Sigma J → Y →ₗ[ZMod p] ZMod p)

open PhaseDetection.Tensor

variable (q : CirclePhase p (∀ v, X v)) (r : CirclePhase p Y)
variable [Fintype V] [Nonempty V] [DecidableEq V] [∀ v, Fintype (J v)]
  [∀ v, Fintype (X v)] [Fintype Y]

/-- Existence at any positive size is equivalent to the finite graph
criterion. Size two and the nonzero one-copy catalyst follow together. -/
theorem two_copy_criterion (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) :
    ((∃ k : ℕ, 0 < k ∧ Projective L M q r (Fin k)) ↔
      ∃ a : Alignment L M, (phaseData L q (a.back r)).Proportional ∧
        (phaseData L q (a.back r)).graph.Balanced) ∧
    ((∃ k : ℕ, 0 < k ∧ Projective L M q r (Fin k)) →
      Projective L M q r (Fin 2) ∧
      ∃ a : Alignment L M, expand (auxRead (parties L)) (flagWeight L M q r a) identity ≠ 0 ∧
        FlagConversion L M q r a) := by
  have h : (∃ k : ℕ, 0 < k ∧ Projective L M q r (Fin k)) ↔ Projective L M q r (Fin 2) := by
    refine ⟨?_,fun h => ⟨2,by decide,h⟩⟩
    rintro ⟨k,hk,he⟩
    let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact projective_two L M q r hc hm he
  exact ⟨h.trans (projective_two_iff L M q r hc hm), fun he =>
    ⟨h.mp he,projective_catalyst L M q r hc hm (h.mp he)⟩⟩

variable (a : Alignment L M)

theorem two_copy_failure (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))
    (hp : (phaseData L q (a.back r)).Proportional) :
    ¬ Projective L M q r (Fin 2) ↔
      ∃ v n b, n < 2 * Fintype.card V ∧
        (phaseData L q (a.back r)).graph.pairs.Walk v v n b ∧ b ≠ 1 := by
  rw [projective_solves L M q r hc hm a,Blocks.solves_iff_graph,and_iff_right hp,
    Graph.fail_two_iff]

theorem one_copy_failure (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))
    (h : Projective L M q r (Fin 2)) :
    ¬ Projective L M q r (Fin 1) ↔
      ∃ v w n b u, n < Fintype.card V ∧
        (phaseData L q (a.back r)).graph.pairs.Walk v w n b ∧
        (phaseData L q (a.back r)).graph.edge w v u ∧ ¬ IsSquare (u / b) := by
  rw [projective_solves L M q r hc hm a,Blocks.solves_iff_graph] at h
  rw [projective_solves L M q r hc hm a,Blocks.solves_iff_graph,and_iff_right h.1,
    Graph.fail_one_iff h.2]

end PhaseRigidity
