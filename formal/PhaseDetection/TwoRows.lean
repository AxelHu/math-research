import PhaseDetection.Rank
import PhaseDetection.GlueKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Exactly what two copies see

Every disjoint-support pair yields a two-row balanced test. Conversely,
after subtracting a common row, any balanced two-row test arises this way.
-/

open Finset
namespace PhaseDetection

open Refinement Glue

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {Q : QuadraticForm F V}

theorem two_defect_eq_zero (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hq : Hidden L Q) {π τ : J → Equiv.Perm (Fin 2)} {X Y : Fin 2 → V}
    (hm : Match L π τ X Y) : defect Q X Y = 0 := by
  have hz (j : J) : L j (X 0 - Y 0) * L j (X 0 - Y 1) = 0 := by
    rw [map_sub, map_sub]
    have h0 := (hm j 0).1
    have h1 := (hm j 1).1
    have hne := (π j).injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    generalize π j 0 = a at h0 hne
    generalize π j 1 = b at h1 hne
    fin_cases a <;> fin_cases b <;> simp_all
  have add := hm.sum_eq hinj
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at add
  have e : (X 0 - Y 0) + (X 0 - Y 1) = X 0 - X 1 := by
    rw [show X 1 = Y 0 + Y 1 - X 0 by rw [← add, add_sub_cancel_left]]
    abel
  have hh := hq _ _ hz
  rw [e] at hh
  rw [← hm.defect_translate hinj Q (-X 0)]
  simp only [defect, Fin.sum_univ_two, translate, neg_add_cancel, map_zero, zero_add]
  rw [show -X 0 + X 1 = -(X 0 - X 1) by abel,
    show -X 0 + Y 0 = -(X 0 - Y 0) by abel, show -X 0 + Y 1 = -(X 0 - Y 1) by abel]
  simp only [Q.map_neg, hh, sub_self]

theorem hidden_iff_two_defects (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y) :
    Hidden L Q ↔ ∀ (π τ : J → Equiv.Perm (Fin 2)) (X Y : Fin 2 → V),
      Match L π τ X Y → defect Q X Y = 0 := by
  classical
  refine ⟨fun h _ _ _ _ hm => two_defect_eq_zero hinj h hm, ?_⟩
  intro h u v hd
  let π : J → Equiv.Perm (Fin 2) :=
    fun j => if L j u = 0 then Equiv.refl _ else Equiv.swap 0 1
  let X : Fin 2 → V := ![0, u + v]
  let Y : Fin 2 → V := ![u, v]
  have hm : Match L π π X Y := by
    intro j i
    by_cases he : L j u = 0
    · fin_cases i <;> simp [X, Y, π, he]
    · have hv := (mul_eq_zero.mp (hd j)).resolve_left he
      fin_cases i <;> simp [X, Y, π, he, hv]
  have hz := h π π X Y hm
  simpa [defect, X, Y, Fin.sum_univ_two, sub_eq_zero] using hz

theorem hidden_iff_two_moments [Fintype F] [Fintype V]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Hidden L Q ↔ ∀ π τ : J → Equiv.Perm (Fin 2),
      moment L Q π τ ψ 1 = moment L Q π τ ψ 0 := by
  rw [hidden_iff_two_defects hinj]
  simp_rw [moment_eq_unphased_iff L Q _ _ hF hψ]

end PhaseDetection
