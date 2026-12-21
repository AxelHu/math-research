import PhaseDetection.GlueKernel
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Minimal words in two disjoint supports

A linear functional nonzero on a given codeword remains nonzero on a
minimal word supported there. Append the functional as an extra
coordinate, and apply the quadratic minimal-support lemma to its square.
Two applications give a disjoint pair with rigid support lines.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {Q : QuadraticForm F V}

/-- Every vector supported on the same set is a scalar multiple. -/
def Rigid (L : J → V →ₗ[F] F) (x : V) : Prop :=
  ∀ y, SupportedOn L x y → ∃ a : F, y = a • x

theorem Rigid.smul {x : V} (h : Rigid L x) {a : F} (ha : a ≠ 0) :
    Rigid L (a • x) := by
  intro y hy
  obtain ⟨b, rfl⟩ := h y (fun j hj => hy j (by rw [map_smul, hj, smul_zero]))
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ b ha]⟩

/-- Pick a minimal word avoiding a hyperplane. -/
theorem rigid_subword [Fintype J]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (b : V →ₗ[F] F) {x : V} (hx : b x ≠ 0) :
    ∃ y, SupportedOn L x y ∧ b y ≠ 0 ∧ Rigid L y := by
  let S : Submodule F V :=
    { carrier := {u | SupportedOn L x u}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {u v} (hu : SupportedOn L x u) (hv : SupportedOn L x v) j hj => by
        rw [map_add, hu j hj, hv j hj, zero_add]
      smul_mem' := fun a u (hu : SupportedOn L x u) j hj => by
        rw [map_smul, hu j hj, smul_zero] }
  let ℓ : Option J → V →ₗ[F] F := fun i => Option.elim i b L
  let q := QuadraticMap.linMulLin b b
  have sep : ∀ u ∈ S, (∀ i, ℓ i u = 0) → u = 0 := by
    intro u _ h
    exact hinj _ _ (fun j => (h (some j)).trans (map_zero _).symm)
  have add : ∀ u ∈ S, ∀ v ∈ S, (∀ i, ℓ i u * ℓ i v = 0) →
      q (u - v) = q u + q v := by
    intro u _ v _ hd
    have hz : b u * b v = 0 := hd none
    rcases mul_eq_zero.mp hz with hu | hv
    · simp [q, QuadraticMap.linMulLin_apply, hu]
    · simp [q, QuadraticMap.linMulLin_apply, hv]
  have mem : x ∈ S := fun _ h => h
  obtain ⟨y, hy, hn, line⟩ :=
    minimal_support_line S ℓ q sep add ⟨x, mem, mul_ne_zero hx hx⟩
  have nonzero : b y ≠ 0 := left_ne_zero_of_mul (show b y * b y ≠ 0 from hn)
  refine ⟨y, hy, nonzero, ?_⟩
  intro w hw
  apply line w (fun j hj => hw j (hy j hj))
  rintro (_ | j) he
  · exact (nonzero he).elim
  · exact hw j he

/-- A nonhidden direction has a disjoint witness of minimal words. -/
theorem rigid_pair [Fintype J]
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y) (hq : ¬Hidden L Q) :
    ∃ x y, (∀ j, L j x * L j y = 0) ∧ Rigid L x ∧ Rigid L y ∧
      Q.polarBilin x y ≠ 0 := by
  unfold Hidden at hq
  push Not at hq
  obtain ⟨u, v, hd, hne⟩ := hq
  have h : Q.polarBilin u v ≠ 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    intro he
    exact hne (by rw [add_comm (Q u), ← sub_eq_iff_eq_add, sub_eq_zero.mp he])
  obtain ⟨x, hux, hn, rx⟩ := rigid_subword hinj (Q.polarBilin.flip v) (x := u) h
  obtain ⟨y, hvy, hxy, ry⟩ := rigid_subword hinj (Q.polarBilin x) (x := v) hn
  refine ⟨x, y, fun j => ?_, rx, ry, hxy⟩
  exact mul_eq_zero.mpr ((mul_eq_zero.mp (hd j)).imp (hux j) (hvy j))

/-- Normalize two minimal words relative to two specified, nonzero gains. -/
theorem rigid_normalize {x y : V} (hd : ∀ j, L j x * L j y = 0) (rx : Rigid L x)
    (ry : Rigid L y) (hne : Q.polarBilin x y ≠ 0)
    {j k : J} (hj : L j x ≠ 0) (hk : L k y ≠ 0) {r : F} (hr : r ≠ 0) :
    ∃ u v, (∀ i, L i u * L i v = 0) ∧ Rigid L u ∧ Rigid L v ∧
      L j u = 1 ∧ L k v = r ∧ Q.polarBilin u v ≠ 0 := by
  let a := (L j x)⁻¹
  let b := r / L k y
  have ha : a ≠ 0 := inv_ne_zero hj
  have hb : b ≠ 0 := div_ne_zero hr hk
  refine ⟨a • x, b • y, ?_, rx.smul ha, ry.smul hb, ?_, ?_, ?_⟩
  · intro i
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, hd, mul_zero]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hj]
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hk]
  · rw [map_smul Q.polarBilin, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero ha (mul_ne_zero hb hne)

end PhaseDetection.Glue
