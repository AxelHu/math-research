import ConicDetection.Projective
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sigma

/-!
# Harmonic completions over a finite field

With the first three ordered sites fixed, exactly three unused positions
give a harmonic fourth site. Marking an ordered triple thus gives the
exact harmonic probability without any asymptotic estimates.
-/

namespace ConicDetection.Harmonic

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

def targets (F : Type*) [Field F] [DecidableEq F] : Finset (Option F) :=
  {some (-1), some 2, some (1/2)}

theorem targets_card (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    #(targets F) = 3 := by
  have hn : (-1 : F) ≠ 2 := by
    intro h
    apply h3
    linear_combination -h
  have ha : (-1 : F) ≠ 1/2 := by
    intro h
    apply h3
    linear_combination -(eq_div_iff h2 |>.mp h)
  have hb : (2 : F) ≠ 1/2 := by
    intro h
    apply h3
    linear_combination (eq_div_iff h2 |>.mp h)
  rw [targets, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hb, -one_div]
  · simp [hn, ha, -one_div]

private theorem not_base (h2 : (2 : F) ≠ 0) :
    (none : Option F) ∉ targets F ∧ some 0 ∉ targets F ∧ some 1 ∉ targets F := by
  have hn : (1 : F) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  have ht : (1 : F) ≠ 2 := by
    intro h
    apply one_ne_zero (α := F)
    linear_combination -h
  simp [targets, hn, h2.symm, ht, ht.symm]

abbrev Triple (F : Type*) := Fin 3 ↪ Option F

variable [Fintype F]

def completions (t : Triple F) : Finset (Option F) :=
  univ.filter fun x => (normalization (t 0) (t 1) (t 2)).act x ∈ targets F

theorem unused (h2 : (2 : F) ≠ 0) (t : Triple F) {x : Option F} (hx : x ∈ completions t)
    (i : Fin 3) : x ≠ t i := by
  obtain ⟨h0,h1,h2'⟩ := normalizes (t.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (t.injective.ne (by decide : (0 : Fin 3) ≠ 2)) (t.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  rintro rfl
  have he := (mem_filter.mp hx).2
  obtain ⟨hn,hz,ho⟩ := not_base h2
  fin_cases i
  · exact hn (h0 ▸ he)
  · exact hz (h1 ▸ he)
  · exact ho (h2' ▸ he)

theorem completions_card (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (t : Triple F) :
    #(completions t) = 3 := by
  let g := normalization (t 0) (t 1) (t 2)
  have hg : g.det ≠ 0 := normalization_det (t.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (t.injective.ne (by decide : (0 : Fin 3) ≠ 2)) (t.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  let e := Equiv.ofBijective g.act (Finite.injective_iff_bijective.mp (g.injective hg))
  rw [completions, card_filter]
  calc
    _ = ∑ x : Option F, if x ∈ targets F then 1 else 0 :=
      Equiv.sum_comp e (fun x => if x ∈ targets F then (1 : ℕ) else 0)
    _ = #(targets F) := by simp
    _ = 3 := targets_card h2 h3

/-- The ratio of marked completions to all ordered quadruples is 3/(q-2),
written without division. -/
theorem marked_count (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Fintype.card (Σ t : Triple F, ↥(completions t)) * (Fintype.card F - 2) =
      3 * Fintype.card (Fin 4 ↪ Option F) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, completions_card h2 h3, sum_const, card_univ,
    smul_eq_mul, Triple, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_option]
  rw [Nat.descFactorial_succ (Fintype.card F + 1) 3,
    show Fintype.card F + 1 - 3 = Fintype.card F - 2 by omega]
  ring

end ConicDetection.Harmonic
