module

public import FourGame.Perfect

@[expose] public section

/-!
# The diagonal and its orthogonal complement

For K(x,y) = J(Mx,y) on the two original summands, the right-hand
summands are (u,u) and (-Mv,v). The coordinate transformations are
additive, and each pair of the four questions determines the input.
The polarizations used at the four players may be chosen independently.
-/

noncomputable section

namespace FourGame

variable {G : Type*} [AddCommGroup G]

/-- The two automorphisms are M and I+M, respectively. -/
structure Diagonal (G : Type*) [AddCommGroup G] where
  M : G ≃+ G
  U : G ≃+ G
  hU : ∀ x, U x = x + M x

namespace Diagonal

variable (D : Diagonal G)

def v : (G × G) →+ G :=
  D.U.symm.toAddMonoidHom.comp (AddMonoidHom.snd G G - AddMonoidHom.fst G G)

def u : (G × G) →+ G := AddMonoidHom.snd G G - D.v

theorem apply_v (x : G × G) : D.U (D.v x) = x.2 - x.1 := D.U.apply_symm_apply _

theorem fst_eq (x : G × G) : x.1 = D.u x - D.M (D.v x) := by
  change x.1 = x.2 - D.v x - D.M (D.v x)
  rw [sub_sub, ← D.hU, apply_v, sub_sub_cancel]

theorem snd_eq (x : G × G) : x.2 = D.u x + D.v x := (sub_add_cancel x.2 _).symm

def table (B : Fin 4 → Pairing G) : Table G := ⟨D.u,D.v,B⟩

def rightForm (J K : Pairing G) : Pairing G := pull J D.M.toAddMonoidHom + K

def forms (J K : Pairing G) : Fin 4 → Pairing G := ![J,K,J+K,D.rightForm J K]

theorem decomposition {J K : Pairing G}
    (hl : ∀ x y, K x y = J (D.M x) y)
    (hr : ∀ x y, K x y = J x (D.M y)) (x y : G × G) :
    J x.1 y.1 + K x.2 y.2 =
      (J+K : Pairing G) (D.u x) (D.u y) + D.rightForm J K (D.v x) (D.v y) := by
  rw [D.fst_eq x, D.fst_eq y, D.snd_eq x, D.snd_eq y]
  simp only [rightForm, pull_apply, AddEquiv.coe_toAddMonoidHom, map_add, map_sub,
    AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  rw [hl (D.v x) (D.u y), hr (D.u x) (D.v y)]
  abel

theorem compatible {J K : Pairing G} {B : Fin 4 → Pairing G}
    (hl : ∀ x y, K x y = J (D.M x) y)
    (hr : ∀ x y, K x y = J x (D.M y))
    (hb : ∀ i x y, alt (B i) x y = D.forms J K i x y) :
    (D.table B).Compatible := by
  intro x y
  simp only [table, hb]
  exact D.decomposition hl hr x y

/-- The diagonal game with any four specified polarizations. -/
theorem perfect [Fintype G] [DecidableEq G] {J K : Pairing G} {B : Fin 4 → Pairing G}
    (hl : ∀ x y, K x y = J (D.M x) y)
    (hr : ∀ x y, K x y = J x (D.M y))
    (hb : ∀ i x y, alt (B i) x y = D.forms J K i x y) :
    ∃ P : (D.table B).Phases,
      PerfectFor (Bool × G) (D.table B).read (fun x => cis (P.target x)) :=
  Table.exists_perfect (D.compatible hl hr hb)

theorem pair_zero (B : Fin 4 → Pairing G) {i j : Fin 4} (hij : i < j)
    (x : G × G) (hi : (D.table B).read i x = 0) (hj : (D.table B).read j x = 0) :
    x = 0 := by
  have huv (hu : D.u x = 0) (hv : D.v x = 0) : x = 0 := by
    apply Prod.ext
    · rw [D.fst_eq, hu, hv, map_zero, sub_zero]; rfl
    rw [D.snd_eq, hu, hv, add_zero]; rfl
  have ha := D.fst_eq x
  have hb := D.snd_eq x
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬_ ) hij)
  · exact Prod.ext hi hj
  · change x.1 = 0 at hi
    change D.u x = 0 at hj
    rw [hi, hj, zero_sub, eq_comm, neg_eq_zero, AddEquiv.map_eq_zero_iff] at ha
    exact huv hj ha
  · change x.1 = 0 at hi
    change D.v x = 0 at hj
    rw [hi, hj, map_zero, sub_zero] at ha
    exact huv ha.symm hj
  · change x.2 = 0 at hi
    change D.u x = 0 at hj
    rw [hi, hj, zero_add] at hb
    exact huv hj hb.symm
  · change x.2 = 0 at hi
    change D.v x = 0 at hj
    rw [hi, hj, add_zero] at hb
    exact huv hb.symm hj
  exact huv hi hj

theorem pair_bijective [Finite G] (B : Fin 4 → Pairing G) {i j : Fin 4} (hij : i ≠ j) :
    Function.Bijective (fun x => ((D.table B).read i x, (D.table B).read j x)) := by
  let L := ((D.table B).read i).prod ((D.table B).read j)
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    rcases lt_or_gt_of_ne hij with h|h
    · exact D.pair_zero B h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    exact D.pair_zero B h x (congrArg Prod.snd hx) (congrArg Prod.fst hx)
  exact ⟨hin,Finite.injective_iff_surjective.mp hin⟩

end Diagonal

end FourGame
