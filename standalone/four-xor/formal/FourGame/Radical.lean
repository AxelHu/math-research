module

public import FourGame.Normalize
public import FourGame.Symplectic

@[expose] public section

/-!
# An eigenvalue choice that survives compression

The radical is the kernel of the total pairing. On it, every refinement
is a character. Subtract an extension of that character and compensate
the two original coordinates. This preserves the binary target at every
input, and avoids cancellation of repeated labels in the compressed sum.
-/

noncomputable section

namespace FourGame.Table.Phases

variable {G : Type*} [AddCommGroup G] {T : Table G} (P : T.Phases)

def Vanishes : Prop := ∀ x, T.total x = 0 → P.q x = 0

theorem q_zero : P.q 0 = 0 := by
  have he := P.law 0 0
  simp only [map_zero, add_zero] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

def restricted : T.total.ker →+ Angle where
  toFun x := P.q x
  map_zero' := P.q_zero
  map_add' x y := by
    have hx : T.total (x : G × G) = 0 := x.property
    change P.q ((x : G × G) + y) = _
    rw [P.law, hx, AddMonoidHom.zero_apply, add_zero]

def pieces (χ : (G × G) →+ Angle) : Fin 4 → G → Angle :=
  ![fun a => χ (a,0), fun b => χ (0,b), fun _ => 0, fun _ => 0]

theorem sum_pieces (χ : (G × G) →+ Angle) (x : G × G) :
    (∑ i, pieces χ i (T.read i x)) = χ x := by
  rw [Fin.sum_univ_four]
  change χ (x.1,0) + χ (0,x.2) + 0 + 0 = _
  rw [add_zero, add_zero, ← map_add]
  simp

def adjust (χ : (G × G) →+ Angle) : T.Phases where
  q x := P.q x - χ x
  a i d := P.a i d + pieces χ i d
  law x y := by
    dsimp only
    rw [map_add, sub_add_sub_comm, P.law]
    abel
  order x := by
    have he : T.corrected (fun z => P.q z - χ z) (fun i d => P.a i d + pieces χ i d) x =
        T.corrected P.q P.a x := by
      simp only [corrected, Finset.sum_add_distrib, sum_pieces]
      abel
    rw [he]
    exact P.order x

theorem adjust_target (χ : (G × G) →+ Angle) : (P.adjust χ).target = P.target := by
  funext x
  simp only [adjust, target, corrected, Finset.sum_add_distrib, sum_pieces]
  abel

theorem vanishing_choice :
    ∃ Q : T.Phases, Q.Vanishes ∧ Q.target = P.target := by
  obtain ⟨χ,hχ⟩ := Cyclic.extend T.total.ker P.restricted
  refine ⟨P.adjust χ, fun x hx => ?_, P.adjust_target χ⟩
  change P.q x - χ x = 0
  exact sub_eq_zero.mpr (hχ ⟨x,hx⟩).symm

end FourGame.Table.Phases
