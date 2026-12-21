import PhaseDetection.MDSWiring
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Dimension of the space of hidden directions modulo local phases

Polar coefficients on unordered pairs of basis vectors, including the
diagonal, identify all quadratic forms with a coordinate space. Removing
the independent readout squares leaves (d-1 choose 2) dimensions.
-/

namespace PhaseDetection.MDS

open Finset
open scoped Classical

variable {F V J A : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ}

/-- The polar coefficients of Q in an arbitrary list of vectors. -/
def entries (e : A → V) : QuadraticForm F V →ₗ[F] (Sym2 A → F) where
  toFun Q p := QuadraticMap.polarSym2 Q (p.map e)
  map_add' Q R := by
    refine funext (Sym2.ind ?_)
    intro i j
    simp only [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, Pi.add_apply,
      QuadraticMap.polar, QuadraticMap.add_apply]
    abel
  map_smul' c Q := by
    refine funext (Sym2.ind ?_)
    intro i j
    simp only [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, Pi.smul_apply,
      QuadraticMap.polar, QuadraticMap.smul_apply, RingHom.id_apply, smul_sub]

theorem entries_apply (e : A → V) (Q : QuadraticForm F V) (i j : A) :
    entries e Q s(i,j) = Q.polarBilin (e i) (e j) := rfl

section Coordinates

variable [Fintype A] [DecidableEq A] (e : A → V) (l : A → V →ₗ[F] F)

/-- Matrix with the prescribed symmetric entries in the coordinates l. -/
def fromEntries (v : Sym2 A → F) : V →ₗ[F] V →ₗ[F] F :=
  ∑ i, ∑ j, v s(i,j) • (l i).smulRight (l j)

theorem fromEntries_apply (he : ∀ i j, l i (e j) = if i = j then 1 else 0)
    (v : Sym2 A → F) (a b : A) :
    fromEntries l v (e a) (e b) = v s(a,b) := by
  simp only [fromEntries, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_eq_mul, he]
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem entries_bijective (hF : ringChar F ≠ 2)
    (he : ∀ i j, l i (e j) = if i = j then 1 else 0)
    (decomp : ∀ x, (∑ i, l i x • e i) = x) :
    Function.Bijective (entries (F := F) e) := by
  constructor
  · intro Q R eq
    apply QuadraticMap.polarBilin_injective (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero hF))
    apply LinearMap.ext₂
    intro x y
    have pairs (i j : A) : Q.polarBilin (e i) (e j) = R.polarBilin (e i) (e j) :=
      congrFun eq s(i,j)
    rw [← decomp x, ← decomp y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pairs]
  · intro v
    let B := fromEntries l v
    refine ⟨(2 : F)⁻¹ • LinearMap.BilinMap.toQuadraticMap B, funext (Sym2.ind ?_)⟩
    intro i j
    have eval (a b : A) : B (e a) (e b) = v s(a,b) := fromEntries_apply e l he v a b
    rw [entries_apply, QuadraticMap.polarBilin_apply_apply]
    have scale (Q : QuadraticForm F V) (r : F) (x y : V) :
        QuadraticMap.polar (r • Q) x y = r * QuadraticMap.polar Q x y := by
      simp only [QuadraticMap.polar, QuadraticMap.smul_apply, smul_eq_mul, mul_sub]
    rw [scale, LinearMap.BilinMap.polar_toQuadraticMap, eval, eval,
      show s(j,i) = s(i,j) from Sym2.eq_swap, ← two_mul,
      inv_mul_cancel_left₀ (Ring.two_ne_zero hF)]

end Coordinates

variable [Fintype J]

/-- The full quadratic space has the dimension of symmetric matrices. -/
theorem Full.quadratic_coordinates (h : Full L d) (hF : ringChar F ≠ 2) :
    ∃ S : Finset J, S.card = d ∧ Nonempty (QuadraticForm F V ≃ₗ[F] (Sym2 S → F)) := by
  obtain ⟨S, hs⟩ := h.basis_set
  let l := fun j : S => L j.val
  have unit (i : S) : ∃ e : V, ∀ j : S, l j e = if j = i then 1 else 0 := by
    obtain ⟨e, he⟩ := (h.project S hs).2 (fun j => if j = i then 1 else 0)
    exact ⟨e, fun j => congrFun he j⟩
  choose e he using unit
  have decomp (x : V) : (∑ i, l i x • e i) = x := by
    apply (h.project S hs).1
    funext j
    change l j (∑ i, l i x • e i) = l j x
    rw [map_sum, sum_eq_single j]
    · rw [map_smul, he, if_pos rfl, smul_eq_mul, mul_one]
    · intro i _ hne
      rw [map_smul, he, if_neg (Ne.symm hne), smul_zero]
    · simp
  exact ⟨S, hs, ⟨LinearEquiv.ofBijective (entries e)
    (entries_bijective e l hF (fun i j => he j i) decomp)⟩⟩

theorem Full.finrank_quadratic (h : Full L d) (hF : ringChar F ≠ 2) :
    Module.finrank F (QuadraticForm F V) = (d+1).choose 2 := by
  obtain ⟨S, hs, ⟨e⟩⟩ := h.quadratic_coordinates hF
  rw [e.finrank_eq, Module.finrank_pi, Sym2.card, Fintype.card_coe, hs]

/-- The number of independent hidden quadratic directions after removing
all local phases, without any assumption on the size of the field. -/
theorem Full.finrank_hidden_quotient (h : Full L d) (hF : ringChar F ≠ 2) :
    Module.finrank F (QuadraticForm F V ⧸ squareSpace L) = (d-1).choose 2 := by
  obtain ⟨_, _, ⟨e⟩⟩ := h.quadratic_coordinates hF
  haveI : Module.Finite F (QuadraticForm F V) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  have ht := (squareSpace L).finrank_quotient_add_finrank
  rw [h.finrank_quadratic hF, h.finrank_squareSpace hF] at ht
  have hp := h.pos
  have choose : (d+1).choose 2 = d + ((d-1) + (d-1).choose 2) := by
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
    have hstep := Nat.choose_succ_succ (d-1) 1
    rw [show (d-1).succ = d by omega, Nat.choose_one_right] at hstep
    rw [hstep]
  omega

end PhaseDetection.MDS
