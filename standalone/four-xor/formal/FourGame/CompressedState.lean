module

public import FourGame.Compression

@[expose] public section

/-!
# A nonzero compressed eigenstate

The coefficient of the origin counts its fiber. All of its terms are
one, by the radical condition. Normalizing the resulting vector gives
a strategy of local dimension twice the square root of the group order.
-/

noncomputable section

namespace FourGame.Table.Compression

open Monomial Finset

variable {G : Type*} [AddCommGroup G] {T : Table G} (C : T.Compression) (P : T.Phases)

def term (b : Parameters G) : Space (SmallLabels G) :=
  cis (P.coefficient b) • ket (C.tuple (T.label b))

theorem op_term (x : G × G) (b : Parameters G) :
    (C.joint P x).op (C.term P b) = cis (P.target x) • C.term P (branchUpdate x b) := by
  rw [term, map_smul, op_ket, smul_smul, ← cis_add, angle_joint, P.term_phase,
    perm_joint, P.term_label, cis_add, mul_smul, term]

def origin : SmallLabels G := C.tuple (T.label (false,0))

theorem origin_entry (h : T.Compatible) (hr : P.Vanishes) (b : Parameters G) :
    (C.term P b).ofLp C.origin = if C.tuple (T.label b) = C.origin then 1 else 0 := by
  rw [term, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases he : C.tuple (T.label b) = C.origin
  · have hz := hr b.2 (C.fiber_radical h b he)
    rw [he, ite_eq_left rfl, Phases.coefficient, hz, neg_zero, cis_zero, mul_one]
  rw [ite_eq_right (Ne.symm he), ite_eq_right he, mul_zero]

variable [Fintype G]

def vector : Space (SmallLabels G) := ∑ b, C.term P b

theorem origin_count (h : T.Compatible) (hr : P.Vanishes) :
    (C.vector P).ofLp C.origin =
      ((univ.filter fun b => C.tuple (T.label b) = C.origin).card : ℂ) := by
  simp only [vector, coord_sum, C.origin_entry P h hr, sum_boole]

theorem nonzero (h : T.Compatible) (hr : P.Vanishes) : C.vector P ≠ 0 := by
  have hn : 0 < (univ.filter fun b => C.tuple (T.label b) = C.origin).card :=
    card_pos.mpr ⟨(false,0), mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  intro hz
  have he := C.origin_count P h hr
  rw [hz] at he
  exact (Nat.cast_ne_zero.mpr hn.ne') he.symm

def state : Space (SmallLabels G) := (‖C.vector P‖ : ℂ)⁻¹ • C.vector P

theorem unit (h : T.Compatible) (hr : P.Vanishes) : ‖C.state P‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℂ) (C.nonzero P h hr)

theorem op_vector (x : G × G) :
    (C.joint P x).op (C.vector P) = cis (P.target x) • C.vector P := by
  rw [vector, map_sum, smul_sum]
  exact Fintype.sum_equiv (branchUpdate x) _ _ (C.op_term P x)

def observable (i : Fin 4) (d : G) : Operator (Bool × WeylBasis G) :=
  (C.site P i d).op

theorem tensor_eigen (x : G × G) :
    jointOp (fun i => C.observable P i (T.read i x)) (C.state P) =
      cis (P.target x) • C.state P := by
  unfold observable
  rw [jointOp_monomial]
  change (C.joint P x).op _ = _
  rw [state, map_smul, op_vector, smul_comm]

include C
theorem perfect_of_vanishes (h : T.Compatible) (hr : P.Vanishes) :
    PerfectFor (Bool × WeylBasis G) T.read (fun x => cis (P.target x)) :=
  perfect_of_eigen _ _ _ P.target_binary (C.observable P) (C.state P) (C.unit P h hr)
    (fun i d => ⟨op_symmetric _ (C.site_order P i d), op_involutive _ (C.site_order P i d)⟩)
    (C.tensor_eigen P)

theorem perfect (h : T.Compatible) :
    PerfectFor (Bool × WeylBasis G) T.read (fun x => cis (P.target x)) := by
  obtain ⟨Q,hQ,he⟩ := P.vanishing_choice
  rw [← he]
  exact C.perfect_of_vanishes Q h hQ

end FourGame.Table.Compression
