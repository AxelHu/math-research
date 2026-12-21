import PhaseDetection.MDSDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit coordinates for the nonlocal directions

Fix any d-1 readouts. Their pairwise products at distinct indices form a
basis modulo the readout squares. To prove independence, a local form that
depends only on these d-1 coordinates first loses all outside coefficients
by evaluation on frames. Its remaining off-diagonal polar entries vanish.
-/

namespace PhaseDetection.MDS

open Finset
open scoped Classical

variable {F V J A : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ}

/-- Unordered pairs of different coordinates of U. -/
abbrev Edges (U : Finset J) := {e : Sym2 U // ¬e.IsDiag}

/-- The product of the two factors is independent of their order. -/
def product (L : J → V →ₗ[F] F) (U : Finset J) : Sym2 U → QuadraticForm F V :=
  Sym2.lift ⟨fun i j => QuadraticMap.linMulLin (L i.val) (L j.val), fun _ _ =>
    QuadraticMap.ext fun _ => mul_comm _ _⟩

theorem product_polar (L : J → V →ₗ[F] F) (U : Finset J) (i j : U) (x y : V) :
    (product L U s(i,j)).polarBilin x y =
      L i.val x * L j.val y + L i.val y * L j.val x := by
  change (QuadraticMap.linMulLin (L i.val) (L j.val)).polarBilin x y = _
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    QuadraticMap.linMulLin_apply, map_add]
  ring

theorem sum_polar [Fintype A] (f : A → QuadraticForm F V) (c : A → F) (x y : V) :
    (∑ i, c i • f i).polarBilin x y = ∑ i, c i * (f i).polarBilin x y := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.sum_apply,
    QuadraticMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Cross terms read out on two coordinate axes give the Kronecker delta
on unordered pairs. -/
theorem product_entry {U : Finset J} {a b : U} (hab : a ≠ b) {x y : V}
    (hx : ∀ i : U, L i.val x = if i = a then 1 else 0)
    (hy : ∀ i : U, L i.val y = if i = b then 1 else 0) (e : Sym2 U) :
    (product L U e).polarBilin x y = if e = s(a,b) then 1 else 0 := by
  revert e
  refine Sym2.ind ?_
  intro i j
  rw [product_polar, hx, hx, hy, hy]
  by_cases hi : i = a
  · subst i
    simp [hab]
  by_cases hk : i = b
  · subst i
    simp [Ne.symm hab]
  simp [hi, hk]

theorem product_zero {U : Finset J} {x : V} (hx : ∀ i ∈ U, L i x = 0)
    (y : V) (e : Sym2 U) : (product L U e).polarBilin x y = 0 := by
  revert e
  refine Sym2.ind ?_
  intro i j
  rw [product_polar, hx i.val i.property, hx j.val j.property, zero_mul, mul_zero, add_zero]

variable [Fintype J]

/-- Eliminate coefficients at readouts outside U. -/
theorem Full.local_entry_zero (h : Full L d) (hF : ringChar F ≠ 2)
    {U : Finset J} (hu : U.card + 1 = d) {Q : QuadraticForm F V}
    (hl : Q ∈ squareSpace L)
    (huOnly : ∀ x, (∀ i ∈ U, L i x = 0) → ∀ y, Q.polarBilin x y = 0)
    (x y : V) (disjoint : ∀ i ∈ U, L i x * L i y = 0) :
    Q.polarBilin x y = 0 := by
  unfold squareSpace at hl
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hl
  have outside (j : J) (hj : j ∉ U) : c j = 0 := by
    obtain ⟨P, he⟩ := h.frame hu hj
    have hz := huOnly P.a (he ▸ P.za) P.b
    rw [P.extract] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Ring.two_ne_zero hF)
  rw [sum_polar]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ U
  · have eq : (QuadraticMap.linMulLin (L i) (L i)).polarBilin x y =
        2 * (L i x * L i y) := by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        QuadraticMap.linMulLin_apply, map_add]
      ring
    rw [eq, disjoint i hi, mul_zero, mul_zero]
  · rw [outside i hi, zero_mul]

theorem Full.axis (h : Full L d) {U : Finset J} (hu : U.card + 1 = d) (a : U) :
    ∃ x, ∀ i : U, L i.val x = if i = a then 1 else 0 := by
  obtain ⟨S, sub, hs⟩ := h.subset U (by omega)
  obtain ⟨x, he⟩ := (h.project S hs).2 (fun j => if j.val = a.val then 1 else 0)
  exact ⟨x, fun i => by
    simpa only [Subtype.ext_iff] using congrFun he ⟨i.val, sub i.property⟩⟩

/-- Each edge coefficient is forced to vanish if their sum is local. -/
theorem Full.edges_independent (h : Full L d) (hF : ringChar F ≠ 2)
    {U : Finset J} (hu : U.card + 1 = d) :
    LinearIndependent F (fun e : Edges U => (squareSpace L).mkQ (product L U e.val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let Q := ∑ e : Edges U, c e • product L U e.val
  have localQ : Q ∈ squareSpace L := by
    have eq : (squareSpace L).mkQ Q = 0 := by
      simpa only [Q, map_sum, map_smul] using hc
    exact Submodule.Quotient.mk_eq_zero _ |>.mp eq
  have polar (x y : V) : Q.polarBilin x y =
      ∑ e : Edges U, c e * (product L U e.val).polarBilin x y :=
    sum_polar (fun e : Edges U => product L U e.val) c x y
  have supported (x : V) (hx : ∀ i ∈ U, L i x = 0) (y : V) : Q.polarBilin x y = 0 := by
    rw [polar]
    exact Finset.sum_eq_zero fun e _ => by rw [product_zero hx, mul_zero]
  rintro ⟨e, he⟩
  revert he
  induction e using Sym2.ind with
  | _ a b =>
    intro he
    have hab : a ≠ b := mt Sym2.mk_isDiag_iff.mpr he
    obtain ⟨x, hx⟩ := h.axis hu a
    obtain ⟨y, hy⟩ := h.axis hu b
    have disjoint (i : J) (hi : i ∈ U) : L i x * L i y = 0 := by
      rw [hx ⟨i, hi⟩, hy ⟨i, hi⟩]
      by_cases ha : (⟨i, hi⟩ : U) = a
      · rw [if_neg (fun hb => hab (ha.symm.trans hb)), mul_zero]
      · rw [if_neg ha, zero_mul]
    have hz := h.local_entry_zero hF hu localQ supported x y disjoint
    rw [polar, sum_eq_single (⟨s(a,b), he⟩ : Edges U)] at hz
    · rw [product_entry hab hx hy, if_pos rfl, mul_one] at hz
      exact hz
    · intro f _ hne
      rw [product_entry hab hx hy, if_neg (fun eq => hne (Subtype.ext eq)), mul_zero]
    · simp

/-- A concrete basis modulo the local subspace, indexed by unordered
pairs from any chosen d-1 readouts. -/
theorem Full.edge_basis (h : Full L d) (hF : ringChar F ≠ 2)
    {U : Finset J} (hu : U.card + 1 = d) :
    ∃ b : Module.Basis (Edges U) F (QuadraticForm F V ⧸ squareSpace L),
      ∀ e, b e = (squareSpace L).mkQ (product L U e.val) := by
  obtain ⟨_, _, ⟨e⟩⟩ := h.quadratic_coordinates hF
  haveI : Module.Finite F (QuadraticForm F V) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  have ind := h.edges_independent hF hu
  have size : Fintype.card (Edges U) = Module.finrank F (QuadraticForm F V ⧸ squareSpace L) := by
    unfold Edges
    rw [h.finrank_hidden_quotient hF, Sym2.card_subtype_not_diag, Fintype.card_coe,
      show d - 1 = U.card by omega]
  exact ⟨Module.Basis.mk ind (ind.span_eq_top_of_card_eq_finrank' size).ge, fun i => Module.Basis.mk_apply _ _ i⟩

end PhaseDetection.MDS
