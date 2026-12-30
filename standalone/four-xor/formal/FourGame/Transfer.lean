module

public import FourGame.Main

@[expose] public section

/-!
# Changing the four polarizations while keeping the same sign

Two choices with the same alternating parts differ by symmetric pairings.
Their refinements move between the raw phase and the local corrections.
This gives the smaller strategy for any prescribed normalized phase data,
even if the original polarizations did not have minimal rank.
-/

noncomputable section

namespace FourGame

open Finset

variable {G : Type*} [AddCommGroup G] {T U : Table G}

theorem same_alt_symmetric {B C : Pairing G} (h : ∀ x y, alt B x y = alt C x y)
    (x y : G) : (B-C : Pairing G) x y = (B-C : Pairing G) y x := by
  have he := h x y
  unfold alt at he
  simp only [AddMonoidHom.sub_apply]
  rw [← sub_eq_zero]
  apply Eq.trans _ (sub_eq_zero.mpr he)
  abel

namespace Table

theorem mult_same_alt (h : ∀ i x y, alt (T.form i) x y = alt (U.form i) x y)
    (i : Fin 4) (x y : G) : alt (T.mult i) x y = alt (U.mult i) x y := by
  have neg (j : Fin 4) : alt (-T.form j) x y = alt (-U.form j) x y := by
    unfold alt
    simp only [AddMonoidHom.neg_apply]
    rw [neg_sub_neg, neg_sub_neg]
    exact (h j y x)
  fin_cases i
  · exact h 0 x y
  · exact h 1 x y
  · exact neg 2
  exact neg 3

namespace Phases

variable (P : T.Phases)

theorem factor (x : G × G) :
    cis (P.target x) = cis (P.q x) * ∏ i, cis (P.a i (T.read i x)) := by
  rw [target, corrected, cis_add]
  congr 1
  rw [cis, FourCircle.exp_sum]
  exact map_prod Circle.coeHom (fun i => (P.a i (T.read i x)).toCircle) univ

theorem transfer (hr : T.read = U.read)
    (h : ∀ i x y, alt (T.form i) x y = alt (U.form i) x y) :
    ∃ Q : U.Phases, Q.target = P.target := by
  choose r hq using fun i =>
    exists_refinement _ (same_alt_symmetric (mult_same_alt h i))
  let q := fun x => P.q x - ∑ i, r i (U.read i x)
  let a := fun i d => P.a i d + r i d
  have he (x) : U.corrected q a x = P.target x := by
    simp only [q,a,corrected,target,sum_add_distrib,hr]
    abel
  have law : Refines U.total q := by
    intro x y
    have hs : (∑ i, r i (U.read i x)) + (∑ i, r i (U.read i y)) =
        (∑ i, r i (U.read i (x+y))) + (T.total x y - U.total x y) := by
      rw [T.total_apply, U.total_apply, hr, ← sum_sub_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [hq, map_add]
      rfl
    unfold q
    rw [sub_add_sub_comm, P.law, hs]
    abel
  exact ⟨⟨q,a,law,fun x => by rw [he]; exact P.order x⟩,funext he⟩

/-- Every existing normalized target on a compatible table with
nondegenerate alternating parts has a compressed realization. -/
theorem compressed [Fintype G] (hc : T.Compatible)
    (ha : ∀ i, Symplectic (T.form i - (T.form i).flip)) :
    PerfectFor (Bool × WeylBasis G) T.read (fun x => cis (P.target x)) := by
  choose B hB using fun i => (ha i).polarize
  let V : Table G := ⟨T.right₁,T.right₂,B⟩
  have eq (i x y) : alt (V.form i) x y = alt (T.form i) x y := (hB i).1 x y
  have hv : V.Compatible := by
    intro x y
    rw [eq, eq, eq, eq]
    exact hc x y
  obtain ⟨Q,hQ⟩ := P.transfer (U := V) rfl (fun i x y => (eq i x y).symm)
  obtain ⟨C⟩ := Table.compression (T := V) (fun i => (hB i).2)
  rw [← hQ]
  exact C.perfect Q hv

end Phases

end Table

end FourGame
