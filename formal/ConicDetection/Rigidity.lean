import ConicDetection.Saturation
import PhaseDetection.Moments

/-!
# Rigidity at maximum length

A bounded agreement code longer than twice the agreement bound has
intersecting nonzero supports. At maximum length the paired refinement of
PhaseDetection is forced to leave both permutations unchanged.
-/

namespace ConicDetection

open Finset PhaseDetection PhaseDetection.Refinement

variable {I J K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
variable [Fintype J] {L : J → V →ₗ[K] K} {r : ℕ}

theorem Agreement.separates (hL : Agreement L r) (h : r < Fintype.card J)
    (x y : V) (he : ∀ j, L j x = L j y) : x = y := by
  by_contra hne
  have hu : hits L x y = univ := eq_univ_of_forall (fun j => mem_hits.mpr (he j))
  have hb := hL x y hne
  rw [hu, card_univ] at hb
  exact h.not_ge hb

/-- The agreement bound implies the intersection of any two nonzero supports. -/
theorem Agreement.intersect (hL : Agreement L r) (h : 2 * r < Fintype.card J)
    (x y : V) (he : ∀ j, L j x * L j y = 0) : x = 0 ∨ y = 0 := by
  classical
  by_contra! hne
  have hu : hits L x 0 ∪ hits L y 0 = univ := by
    apply eq_univ_of_forall
    intro j
    simpa using mul_eq_zero.mp (he j)
  apply h.not_ge
  rw [two_mul, ← card_univ, ← hu]
  exact (card_union_le _ _).trans (Nat.add_le_add (hL _ _ hne.1) (hL _ _ hne.2))

theorem Agreement.hidden (hL : Agreement L r) (h : 2 * r < Fintype.card J)
    (Q : QuadraticForm K V) (u v : V) (he : ∀ j, L j u * L j v = 0) :
    Q (u + v) = Q u + Q v := by
  rcases hL.intersect h u v he with rfl | rfl <;> simp

variable [Fintype I] {π τ : J → Equiv.Perm I} {Q : QuadraticForm K V}
variable {X Y : I → V}

/-- The first and second permutations are fixed, including in the conclusion.
Translation fills the first parameter. The residual defect has rank one. -/
theorem saturated_rigidity (hL : Agreement L r) (hr : 0 < r) (hm : 3 ≤ Fintype.card I)
    (tight : Fintype.card J = Fintype.card I * r)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (c : K) (e : (V × K) ≃ₗ[K] matchingSpace L π τ), c ≠ 0 ∧
      (∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2) ∧
      ∀ w i, (e (w,0)).val.1 i = w ∧ (e (w,0)).val.2 i = w := by
  have hn : 2 * r < Fintype.card J := by
    rw [tight]
    exact Nat.mul_lt_mul_of_pos_right hm hr
  obtain ⟨ρ, c, e, hc, _, hq, hw⟩ := rank_one_linear L Q π τ
    (hL.separates (by omega)) (hL.hidden hn Q) hdet
  have hd : defect Q (e (0,1)).val.1 (e (0,1)).val.2 ≠ 0 := by
    simpa [hq] using hc
  have he := twins_equal hL hr tight (e (0,1)).property hd
  obtain ⟨_, _, hm', hd'⟩ := hdet
  have he' := twins_equal hL hr tight hm' hd'
  subst ρ τ
  exact ⟨c, e, hc, hq, hw⟩

section Moments

variable [Fintype K] [Fintype V]

/-- Every effective wiring itself has a single quadratic Gauss sum. -/
theorem saturated_moment (hL : Agreement L r) (hr : 0 < r) (hm : 3 ≤ Fintype.card I)
    (tight : Fintype.card J = Fintype.card I * r) {ψ : AddChar K ℂ}
    (hneq : moment L Q π τ ψ 1 ≠ moment L Q π τ ψ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ a, moment L Q π τ ψ a =
      Fintype.card V * quadraticSum ψ (a * c) / (Fintype.card V : ℂ) ^ Fintype.card I := by
  obtain ⟨c, e, hc, hq, _⟩ := saturated_rigidity hL hr hm tight (witness_of_moment_ne hneq)
  exact ⟨c, hc, moment_of_parametrization e.toEquiv hq ψ⟩

/-- At saturation a single effective complex moment separates the three classes. -/
theorem saturated_classes (hL : Agreement L r) (hr : 0 < r) (hm : 3 ≤ Fintype.card I)
    (tight : Fintype.card J = Fintype.card I * r) (hK : ringChar K ≠ 2)
    {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    (hneq : moment L Q π τ ψ 1 ≠ moment L Q π τ ψ 0) (a b : K) :
    moment L Q π τ ψ a = moment L Q π τ ψ b ↔ quadraticChar K a = quadraticChar K b := by
  obtain ⟨c, hc, eq⟩ := saturated_moment hL hr hm tight hneq
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq a, eq b, div_left_inj' (pow_ne_zero _ hv), mul_right_inj' hv,
    quadraticSum_scale_eq_iff hK hψ a b hc]

end Moments

end ConicDetection
