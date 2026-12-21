import PhaseDetection.MDSPolar
import PhaseDetection.GlueRows
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Independent readout squares and wiring on MDS readouts

A complementary pair at anchor j extracts the j-th coefficient from a
linear combination of the readout squares. Any information set avoiding
j also gives all the deletion witnesses needed for wiring.
-/

namespace PhaseDetection.MDS

open Glue Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J]
variable {L : J → V →ₗ[F] F} {d : ℕ}

/-- Evaluating the polar form on a frame reads off exactly one coefficient. -/
theorem Frame.extract {j : J} (P : Frame L d j) (c : J → F) :
    QuadraticMap.polarBilin (∑ i, c i • QuadraticMap.linMulLin (L i) (L i)) P.a P.b =
      2 * c j := by
  conv_rhs => rw [← P.columnForm_eq c]
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.sum_apply,
    QuadraticMap.smul_apply, QuadraticMap.linMulLin_apply, smul_eq_mul, map_add,
    columnForm_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Full.independent_squares (h : Full L d) (hF : ringChar F ≠ 2) :
    LinearIndependent F (fun j => QuadraticMap.linMulLin (L j) (L j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq j
  obtain ⟨P⟩ := h.some_frame j
  have he := P.extract c
  rw [eq] at he
  have hz : 2 * c j = 0 := by
    rw [← he, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    simp
  exact (mul_eq_zero.mp hz).resolve_left (Ring.two_ne_zero hF)

/-- In odd characteristic the local quadratic subspace has dimension 2d-1. -/
theorem Full.finrank_squareSpace (h : Full L d) (hF : ringChar F ≠ 2) :
    Module.finrank F (squareSpace L) = 2*d-1 := by
  rw [squareSpace, finrank_span_eq_card (h.independent_squares hF)]
  have ht := h.size
  omega

theorem Full.forces (h : Full L d) (j : J) {S : Finset J} (hs : S.card = d) :
    Forces L j (↑S) := by
  intro x hx
  rw [h.zero_of_many S hs.ge hx, map_zero]

theorem Full.essential (h : Full L d) {j k : J} {S : Finset J} (hs : S.card = d)
    (hj : j ∉ S) (hk : k ∈ S) : Essential L j (↑S) k := by
  obtain ⟨x, hx, hz⟩ := h.unit ((card_erase_add_one hk).trans hs) (j := j) (by simp [hj])
  exact ⟨x, by rw [hx]; exact one_ne_zero, fun i hi hne => hz i (mem_erase.mpr ⟨hne, hi⟩)⟩

/-- The MDS hypotheses supply the switching and addition circuits for
the general multi-direction classification. -/
theorem Full.wiring (h : Full L d) (hd : 2 ≤ d) : Wiring L := by
  have ht := h.size
  have enough (j : J) : d ≤ (univ.erase j).card := by
    rw [card_erase_of_mem (mem_univ j), card_univ]
    omega
  constructor
  · intro j
    obtain ⟨S, sub, hs⟩ := exists_subset_card_eq (enough j)
    have hj : j ∉ S := fun hm => notMem_erase j univ (sub hm)
    obtain ⟨k, hk, l, hl, ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact ⟨↑S, h.forces j hs, k, l, ne, h.essential hs hj hk, h.essential hs hj hl⟩
  · intro j k ne
    have sub : ({k} : Finset J) ⊆ univ.erase j := by
      rw [singleton_subset_iff]
      exact mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    obtain ⟨S, hk, incl, hs⟩ := exists_subsuperset_card_eq sub
      (by rw [card_singleton]; omega) (enough j)
    have hj : j ∉ S := fun hm => notMem_erase j univ (incl hm)
    exact ⟨↑S, h.forces j hs, h.essential hs hj (hk (mem_singleton_self _))⟩

end PhaseDetection.MDS
