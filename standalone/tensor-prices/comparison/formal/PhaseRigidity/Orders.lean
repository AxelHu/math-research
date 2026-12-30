module

public import PhaseRigidity.Unaligned

@[expose] public section

/-!
# Positive copy counts for two input codes

An arbitrary successful size gives size two, and one successful odd
size gives every size. Both tests are invariant under the choice of
scalar alignment. A rank obstruction is included for comparisons that
have no two-copy equivalence.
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

variable (q : CirclePhase p (∀ v, X v)) (r : CirclePhase p Y)
variable [Fintype V] [Nonempty V] [DecidableEq V] [∀ v, Fintype (J v)]
  [∀ v, Fintype (X v)] [Fintype Y] [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem projective_solves (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))
    (a : Alignment L M) :
    Projective L M q r I ↔ (phaseData L q (a.back r)).Solves I := by
  rw [projective_iff_aligned L M q r hc hm a,equivalent_iff_solves L _ _ hc]

theorem projective_two_iff (hc : Configuration L) (hm : Function.Injective (fun y j => M j y)) :
    Projective L M q r (Fin 2) ↔
      ∃ a : Alignment L M, (phaseData L q (a.back r)).Proportional ∧
        (phaseData L q (a.back r)).graph.Balanced := by
  rw [projective_iff L M q r hc hm]
  simp

theorem projective_gl (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))
    (a : Alignment L M) :
    Projective L M q r I ↔ (phaseData L q (a.back r)).Proportional ∧
      ∃ U : V → Matrix.GeneralLinearGroup I (ZMod p),
        ∀ v w b, (phaseData L q (a.back r)).graph.edge v w b →
          (U v).val.transpose * (U w).val = (b : ZMod p) • (1 : Matrix I I (ZMod p)) := by
  rw [projective_solves L M q r hc hm a,Blocks.solves_iff_graph,Graph.solves_iff_GL]

theorem projective_two (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))
    (h : Projective L M q r I) : Projective L M q r (Fin 2) := by
  obtain ⟨a,hp,hb,_⟩ := (projective_iff L M q r hc hm).mp h
  exact (projective_two_iff L M q r hc hm).mpr ⟨a,hp,hb⟩

theorem projective_char_two (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) (hp : p = 2) :
    Projective L M q r I ↔ Projective L M q r (Fin 2) := by
  rw [projective_iff L M q r hc hm,projective_two_iff L M q r hc hm]
  have hh : ringChar (ZMod p) = 2 := by rwa [ZMod.ringChar_zmod_n]
  simp [Graph.char_two_square hh]

theorem projective_trichotomy (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) :
    (∀ k : ℕ, 0 < k → ¬ Projective L M q r (Fin k)) ∨
    (∀ k : ℕ, 0 < k → (Projective L M q r (Fin k) ↔ Even k)) ∨
    (∀ k : ℕ, 0 < k → Projective L M q r (Fin k)) := by
  by_cases h : Nonempty (Alignment L M)
  · obtain ⟨a⟩ := h
    simp_rw [projective_iff_aligned L M q r hc hm a]
    exact equivalent_trichotomy L q (a.back r) hc
  left
  intro k hk he
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact h (projective_alignment L M q r hc hm he)

omit [Nonempty I] in
theorem projective_obstruction (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) (a : Alignment L M)
    (hn : ¬ Projective L M q r (Fin 2)) {d : ℕ} {U : V → Matrix I I (ZMod p)}
    (ha : (phaseData L q (a.back r)).Approx U d) : Fintype.card I ≤ 4 * Fintype.card V * d :=
  Blocks.rank_obstruction (mt (projective_solves L M q r hc hm a).mpr hn) ha

end PhaseRigidity
