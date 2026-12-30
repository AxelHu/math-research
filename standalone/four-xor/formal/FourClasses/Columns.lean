module

public import FourClasses.Rank

@[expose] public section

/-!
# Compressing at a prescribed local image order

This version of FourGame's compressed state uses an arbitrary common label
count. The label of y is the column B(·,y) of the local multiplier. This
also covers a nontrivial radical, with no complement assumption on it.
-/

noncomputable section
namespace FourClasses

open FourGame FourGame.Monomial FourGame.Table Finset

variable {G : Type*} [AddCommGroup G] {m : ℕ} {T : Table G}

structure Column (B : Pairing G) (m : ℕ) where
  label : G → Fin m
  shift : G → Equiv.Perm (Fin m)
  phase : G → Fin m → Angle
  translate : ∀ x y, shift x (label y) = label (x+y)
  evaluate : ∀ x y, phase x (label y) = B x y

def Column.of_size [Finite G] (B : Pairing G) (h : size B = m) : Column B m := by
  letI := finite_image B.flip
  let e : B.flip.range ≃ Fin m := Finite.equivFinOfCardEq ((size_flip B).trans h)
  exact {
    label := fun y => e (B.flip.rangeRestrict y)
    shift := fun x => e.permCongr (Equiv.addLeft (B.flip.rangeRestrict x))
    phase := fun x t => (e.symm t).val x
    translate := by
      intro x y
      rw [Equiv.permCongr_apply, e.symm_apply_apply, map_add]
      rfl
    evaluate := by
      intro x y
      rw [e.symm_apply_apply]
      rfl
  }

def Column.opposite {B : Pairing G} (C : Column B m) : Column (-B) m where
  label := C.label
  shift := C.shift
  phase x y := -C.phase x y
  translate := C.translate
  evaluate x y := congrArg Neg.neg (C.evaluate x y)

structure Model (T : Table G) (m : ℕ) where
  localModel : ∀ i, Column (T.mult i) m

def columns [Finite G] (h : ∀ i, size (T.form i) = m) : Model T m := by
  let C (i) := Column.of_size _ (h i)
  constructor
  intro i
  apply Classical.choice
  fin_cases i
  · exact ⟨C 0⟩
  · exact ⟨C 1⟩
  · exact ⟨(C 2).opposite⟩
  · exact ⟨(C 3).opposite⟩

namespace Model

abbrev LabelsOf (m : ℕ) := Fin 4 → Bool × Fin m

variable (C : Model T m) (P : T.Phases)

def encode (i : Fin 4) (y : Bool × G) : Bool × Fin m :=
  (y.1,(C.localModel i).label y.2)

def tuple (y : Labels G) : LabelsOf m := fun i => C.encode i (y i)

def localOp (i : Fin 4) (d : G) : Monomial (Fin m) where
  perm := (C.localModel i).shift d
  angle t := P.a i d + (C.localModel i).phase d t

def site (i : Fin 4) (d : G) : Monomial (Bool × Fin m) :=
  (C.localOp P i d).control

def joint (x : G × G) : Monomial (LabelsOf m) :=
  tensor fun i => C.site P i (T.read i x)

theorem site_order (i : Fin 4) (d : G) : (C.site P i d).IsInvolution :=
  control_involution _

theorem site_forward (i : Fin 4) (d y : G) :
    (C.site P i d).perm (C.encode i (false,y)) =
      C.encode i ((P.site i d).perm (false,y)) ∧
    (C.site P i d).angle (C.encode i (false,y)) = (P.site i d).angle (false,y) := by
  change (true, (C.localModel i).shift d ((C.localModel i).label y)) =
    (true, (C.localModel i).label (d+y)) ∧
    P.a i d + (C.localModel i).phase d ((C.localModel i).label y) =
      P.a i d + T.mult i d y
  rw [(C.localModel i).translate, (C.localModel i).evaluate]
  exact ⟨rfl,rfl⟩

theorem site_both (i : Fin 4) (d : G) (b : Bool × G) :
    (C.site P i d).perm (C.encode i b) = C.encode i ((P.site i d).perm b) ∧
    (C.site P i d).angle (C.encode i b) = (P.site i d).angle b := by
  rcases b with ⟨(_|_),z⟩
  · exact C.site_forward P i d z
  obtain ⟨y,rfl⟩ := (Equiv.addLeft d).surjective z
  have hw := C.site_forward P i d y
  have hc := C.site_order P i d (C.encode i (false,y))
  have hr := P.site_order i d (false,y)
  change (C.site P i d).perm (C.encode i ((P.site i d).perm (false,y))) =
    C.encode i ((P.site i d).perm ((P.site i d).perm (false,y))) ∧
    (C.site P i d).angle (C.encode i ((P.site i d).perm (false,y))) =
      (P.site i d).angle ((P.site i d).perm (false,y))
  rw [← hw.1, hc.1, hr.1]
  refine ⟨rfl, ?_⟩
  apply add_left_cancel (a := (C.site P i d).angle (C.encode i (false,y)))
  rw [hc.2, hw.2, hr.2]

theorem perm_joint (x : G × G) (b : Labels G) :
    (C.joint P x).perm (C.tuple b) = C.tuple ((P.joint x).perm b) :=
  funext fun i => (C.site_both P i (T.read i x) (b i)).1

theorem angle_joint (x : G × G) (b : Labels G) :
    (C.joint P x).angle (C.tuple b) = (P.joint x).angle b := by
  rw [joint, Phases.joint, tensor_angle, tensor_angle]
  exact Finset.sum_congr rfl fun i _ => (C.site_both P i (T.read i x) (b i)).2

theorem fiber_radical (h : T.Compatible) (b : Parameters G)
    (he : C.tuple (T.label b) = C.tuple (T.label (false,0))) : T.total b.2 = 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [T.total_symmetric h, T.total_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hlabel : (C.localModel i).label (T.read i b.2) = (C.localModel i).label (T.read i 0) :=
    congrArg Prod.snd (congrFun he i)
  rw [← (C.localModel i).evaluate, hlabel, (C.localModel i).evaluate, map_zero, map_zero]

def term (b : Parameters G) : Space (LabelsOf m) :=
  cis (P.coefficient b) • ket (C.tuple (T.label b))

theorem op_term (x : G × G) (b : Parameters G) :
    (C.joint P x).op (C.term P b) = cis (P.target x) • C.term P (branchUpdate x b) := by
  rw [term, map_smul, op_ket, smul_smul, ← cis_add, angle_joint, P.term_phase,
    perm_joint, P.term_label, cis_add, mul_smul, term]

def origin : LabelsOf m := C.tuple (T.label (false,0))

theorem origin_entry (h : T.Compatible) (hr : P.Vanishes) (b : Parameters G) :
    (C.term P b).ofLp C.origin = if C.tuple (T.label b) = C.origin then 1 else 0 := by
  rw [term, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases he : C.tuple (T.label b) = C.origin
  · have hz := hr b.2 (C.fiber_radical h b he)
    rw [he, ite_eq_left rfl, Phases.coefficient, hz, neg_zero, cis_zero, mul_one]
  rw [ite_eq_right (Ne.symm he), ite_eq_right he, mul_zero]

variable [Fintype G]

def vector : Space (LabelsOf m) := ∑ b, C.term P b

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

def state : Space (LabelsOf m) := (‖C.vector P‖ : ℂ)⁻¹ • C.vector P

theorem unit (h : T.Compatible) (hr : P.Vanishes) : ‖C.state P‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℂ) (C.nonzero P h hr)

theorem op_vector (x : G × G) :
    (C.joint P x).op (C.vector P) = cis (P.target x) • C.vector P := by
  rw [vector, map_sum, smul_sum]
  exact Fintype.sum_equiv (branchUpdate x) _ _ (C.op_term P x)

def observable (i : Fin 4) (d : G) : Operator (Bool × Fin m) :=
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
    PerfectFor (Bool × Fin m) T.read (fun x => cis (P.target x)) :=
  perfect_of_eigen _ _ _ P.target_binary (C.observable P) (C.state P) (C.unit P h hr)
    (fun i d => ⟨op_symmetric _ (C.site_order P i d), op_involutive _ (C.site_order P i d)⟩)
    (C.tensor_eigen P)

theorem perfect (h : T.Compatible) :
    PerfectFor (Bool × Fin m) T.read (fun x => cis (P.target x)) := by
  obtain ⟨Q,hQ,he⟩ := P.vanishing_choice
  rw [← he]
  exact C.perfect_of_vanishes Q h hQ

end Model
end FourClasses
end
