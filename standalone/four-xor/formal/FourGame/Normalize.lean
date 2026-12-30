module

public import FourGame.Table

@[expose] public section

/-!
# Turning the quadratic eigenvalue into a binary target

For a quadratic q with multiplier B the function 2q(x)+B(x,x)
is a character. It splits between the two original coordinates.
The diagonal multiplier already splits over the four columns.
Taking a pointwise half of their difference at each site therefore
leaves a target of order dividing two.
-/

noncomputable section

namespace FourGame

variable {X G : Type*} [AddCommGroup X] [AddCommGroup G]

def doubled (B : Pairing X) (q : X → Angle) (x : X) : Angle :=
  q x + q x + B x x

theorem doubled_add {B : Pairing X} {q : X → Angle} (hq : Refines B q)
    (hs : ∀ x y, B x y = B y x) (x y : X) :
    doubled B q (x+y) = doubled B q x + doubled B q y := by
  simp only [doubled, map_add, AddMonoidHom.add_apply, hs y x]
  rw [show q (x+y) = q x + q y - B x y from eq_sub_of_add_eq (hq x y).symm]
  abel

/-- The phase in complex notation is a literal sign. -/
theorem binary_phase (z : Angle) (hz : z+z = 0) :
    (z.toCircle : ℂ) = 1 ∨ (z.toCircle : ℂ) = -1 := by
  rw [← sq_eq_one_iff, sq, ← Circle.coe_mul, ← AddCircle.toCircle_add, hz,
    AddCircle.toCircle_zero, Circle.coe_one]

namespace Table

variable (T : Table G)

def characterPieces (q : G × G → Angle) : Fin 4 → G → Angle :=
  ![fun a => doubled T.total q (a,0), fun b => doubled T.total q (0,b),
    fun _ => 0, fun _ => 0]

theorem pieces_sum {q : G × G → Angle} (h : T.Compatible) (hq : Refines T.total q)
    (x : G × G) :
    ∑ i, T.characterPieces q i (T.read i x) = doubled T.total q x := by
  rw [Fin.sum_univ_four]
  change doubled T.total q (x.1,0) + doubled T.total q (0,x.2) + 0 + 0 = _
  rw [add_zero, add_zero, ← doubled_add hq (T.total_symmetric h)]
  simp

def corrected (q : G × G → Angle) (a : Fin 4 → G → Angle) (x : G × G) : Angle :=
  q x + ∑ i, a i (T.read i x)

theorem normalize {q : G × G → Angle} (h : T.Compatible) (hq : Refines T.total q) :
    ∃ a : Fin 4 → G → Angle, ∀ x, T.corrected q a x + T.corrected q a x = 0 := by
  choose a ha using (fun (i : Fin 4) (d : G) =>
    exists_half (T.mult i d d - T.characterPieces q i d))
  refine ⟨a,fun x => ?_⟩
  rw [corrected, add_add_add_comm, ← Finset.sum_add_distrib]
  simp only [ha, Finset.sum_sub_distrib, ← T.total_apply, T.pieces_sum h hq, doubled]
  abel

/-- The data used in the regular-representation strategy. -/
structure Phases (T : Table G) where
  q : G × G → Angle
  a : Fin 4 → G → Angle
  law : Refines T.total q
  order : ∀ x, T.corrected q a x + T.corrected q a x = 0

theorem has_phases (h : T.Compatible) : Nonempty T.Phases := by
  obtain ⟨q,hq⟩ := T.has_refinement h
  obtain ⟨a,ha⟩ := T.normalize h hq
  exact ⟨⟨q,a,hq,ha⟩⟩

namespace Phases

variable {T : Table G} (P : T.Phases)

def target (x : G × G) : Angle := T.corrected P.q P.a x

theorem target_neg (x : G × G) : -P.target x = P.target x :=
  neg_eq_of_add_eq_zero_left (P.order x)

theorem target_binary (x : G × G) :
    ((P.target x).toCircle : ℂ) = 1 ∨ ((P.target x).toCircle : ℂ) = -1 :=
  binary_phase _ (P.order x)

end Phases

end Table

end FourGame
