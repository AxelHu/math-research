import PhaseDetection.MDSPolar
import PhaseDetection.MDSTrade

/-!
# Exact detection order for quadratic forms on MDS readouts

A form outside the square span is detected by an actual three-row
permutation. Conversely all forms in that span vanish on all trades.
When d is at least three every product of two distinct readouts gives
an explicit example outside the span.
-/

namespace PhaseDetection.MDS

open Glue Refinement Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {Q : QuadraticForm F V}

/-- Nonzero polar difference gives a concrete three-row test. -/
theorem Frame.witness {j : J} {P R : Frame L d j}
    (hne : Q.polarBilin P.a P.b ≠ Q.polarBilin R.a R.b) :
    Match L (P.perm R) (P.perm R) (P.input R 1 1) (R.input P 1 1) ∧
      defect Q (P.input R 1 1) (R.input P 1 1) ≠ 0 := by
  refine ⟨P.matched R 1 1, ?_⟩
  rw [P.response, one_mul, mul_one, Frame.delta]
  exact sub_ne_zero.mpr hne

theorem Frame.not_invisible {j : J} {P R : Frame L d j}
    (hne : Q.polarBilin P.a P.b ≠ Q.polarBilin R.a R.b) : ¬ Invisible L Q := by
  obtain ⟨hm, hd⟩ := Frame.witness hne
  exact fun hi => hd (hi 3 3 le_rfl _ _ _ hm)

variable [Fintype J]

/-- In odd characteristic three rows test the entire square-span condition. -/
theorem Full.three_iff (h : Full L d) (hF : ringChar F ≠ 2) (Q : QuadraticForm F V) :
    Vanishes L 3 Q ↔ Q ∈ squareSpace L := by
  refine ⟨fun hv => ?_, fun hq => invisible_of_mem_squareSpace hq 3⟩
  by_contra hq
  obtain ⟨_, _, _, hne⟩ := h.separating_frames hF hq
  obtain ⟨hm, hd⟩ := Frame.witness hne
  exact hd (hv 3 le_rfl _ _ _ hm)

theorem Full.invisible_iff (h : Full L d) (hF : ringChar F ≠ 2) (Q : QuadraticForm F V) :
    Invisible L Q ↔ Q ∈ squareSpace L :=
  ⟨fun hi => (h.three_iff hF Q).mp (hi 3), invisible_of_mem_squareSpace⟩

theorem Full.complete_three (h : Full L d) (hF : ringChar F ≠ 2) : Complete L 3 :=
  fun Q _ hv => invisible_of_mem_squareSpace ((h.three_iff hF Q).mp hv)

/-- Statement for a single prescribed nonlocal direction, including the
two-row obstruction for arbitrary first and second permutation families. -/
theorem Full.exact_three (h : Full L d) (hF : ringChar F ≠ 2)
    (hq : ¬ Invisible L Q) :
    (∀ k ≤ 2, ∀ (π τ : J → Equiv.Perm (Fin k)) (X Y : Fin k → V),
      Match L π τ X Y → defect Q X Y = 0) ∧
    ∃ (π : J → Equiv.Perm (Fin 3)) (X Y : Fin 3 → V),
      Match L π π X Y ∧ defect Q X Y ≠ 0 := by
  obtain ⟨_, P, R, hne⟩ := h.separating_frames hF (mt invisible_of_mem_squareSpace hq)
  exact ⟨fun _ hk _ _ _ _ hm => (h.vanishes_two Q).defect_zero hk hm,
    P.perm R, _, _, Frame.witness hne⟩

/-- Choose the first partition to put k and l together and the second
partition to separate them. Their polar responses on the product differ. -/
theorem Full.product_not_invisible (h : Full L d) (hd : 3 ≤ d) {k l : J} (hne : k ≠ l) :
    ¬ Invisible L (QuadraticMap.linMulLin (L k) (L l)) := by
  have ht := h.size
  have hp : 0 < ({k,l}ᶜ : Finset J).card := by
    rw [card_compl, card_pair hne]
    omega
  obtain ⟨j, hj⟩ := card_pos.mp hp
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj
  obtain ⟨S, sub, hS⟩ := h.subset {j,k,l} (by
    rw [card_insert_of_notMem (by simp [hj.1, hj.2] : j ∉ ({k,l} : Finset J)), card_pair hne]
    exact hd)
  have hjS : j ∈ S := sub (by simp)
  obtain ⟨P, hP⟩ := h.frame ((card_erase_add_one hjS).trans hS) (notMem_erase j S)
  have hkP : k ∈ P.U := by rw [hP]; exact mem_erase.mpr ⟨(Ne.symm hj.1), sub (by simp)⟩
  have hlP : l ∈ P.U := by rw [hP]; exact mem_erase.mpr ⟨(Ne.symm hj.2), sub (by simp)⟩
  have sub' : ({j,k} : Finset J) ⊆ univ.erase l := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_erase.mpr ⟨hj.2, mem_univ _⟩
    · exact mem_erase.mpr ⟨hne, mem_univ _⟩
  obtain ⟨T, subT, exc, hT⟩ := exists_subsuperset_card_eq sub'
    (show ({j,k} : Finset J).card ≤ d by rw [card_pair hj.1]; omega)
    (show d ≤ (univ.erase l).card by rw [card_erase_of_mem (mem_univ l), card_univ]; omega)
  have hjT : j ∈ T := subT (by simp)
  obtain ⟨R, hR⟩ := h.frame ((card_erase_add_one hjT).trans hT) (notMem_erase j T)
  have hkR : k ∈ R.U := by rw [hR]; exact mem_erase.mpr ⟨(Ne.symm hj.1), subT (by simp)⟩
  have hlR : l ∉ R.U := by
    rw [hR]
    exact fun hl => (notMem_erase l univ) (exc (mem_erase.mp hl).2)
  apply Frame.not_invisible (P := P) (R := R)
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.linMulLin_apply,
    map_add, P.za k hkP, P.za l hlP, R.za k hkR, R.zb l (Ne.symm hj.2) hlR,
    zero_add, add_zero, zero_mul, mul_zero, sub_zero, sub_self]
  exact Ne.symm (mul_ne_zero (R.ne_b h hkR) (R.ne_a h hlR))

theorem Full.exists_nonlocal (h : Full L d) (hd : 3 ≤ d) :
    ∃ Q : QuadraticForm F V, ¬ Invisible L Q := by
  obtain ⟨_, _, _, _, hne⟩ := Finset.one_lt_card.mp
    (show 1 < (univ : Finset J).card by rw [card_univ]; have := h.size; omega)
  exact ⟨_, h.product_not_invisible hd hne⟩

/-- The least sufficient order is exactly three. -/
theorem Full.detectionOrder_eq [Fintype F] [Fintype V] (h : Full L d)
    (hd : 3 ≤ d) (hF : ringChar F ≠ 2) : detectionOrder L = 3 := by
  apply Nat.le_antisymm (detectionOrder_le (h.complete_three hF))
  by_contra! hsmall
  obtain ⟨T, ht⟩ := h.exists_nonlocal hd
  exact ht (detectionOrder_complete L T (h.hidden T)
    ((h.vanishes_two T).mono (by omega)))

end PhaseDetection.MDS
