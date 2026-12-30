module
public import PriceChain.Exchange

@[expose] public section

/-!
# Matching upper bounds in characteristic two

Apply the first exchange and then the inductive equivalence on the
compressed auxiliary alone. All spaces are finite-dimensional over
the original field. For a two-component cycle there is no induction.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

universe u v

variable {K : Type u} [Field K]
    {E X Y Z : Type v} [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {A : Series K E} {P : End K E} {n : ℕ}

lemma Equivalent.join_left {B : Series K X} {C : Series K Y}
    (h : Equivalent B C) (A : Series K E) : Equivalent (join A B) (join A C) := by
  obtain ⟨e,he⟩ := h
  exact ⟨(LinearEquiv.refl K E).prodCongr e,
    fun i x y => congrArg (A i x.1 y.1 + ·) (he i x.2 y.2)⟩

lemma associate (A : Series K E) (B : Series K X) (C : Series K Z) :
    Equivalent (join (join A B) C) (join A (join B C)) :=
  ⟨LinearEquiv.prodAssoc K E X Z,fun i x y => (add_assoc
    (A i x.1.1 y.1.1) (B i x.1.2 y.1.2) (C i x.2 y.2)).symm⟩

lemma append_exchange {B : Series K X} {C : Series K Z}
    (h : Equivalent (join (bump A) (bump B)) (join A B))
    (he : Equivalent (join B C) (join (bump B) C)) :
    Equivalent (join A (join B C)) (join (bump A) (join B C)) :=
  (associate A B C).symm.trans (((h.symm.join_right C).trans
    (associate (bump A) (bump B) C)).trans (he.symm.join_left (bump A)))

lemma triangular_step {a b : ℕ} (h : a < b) :
    a + a * (a-1) / 2 ≤ b * (b-1) / 2 := by
  have he : a + a * (a-1) / 2 = (a+1) * a / 2 := by
    cases a with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel,show (k+1+1)*(k+1) = (k+1)*k + 2*(k+1) by ring,
        Nat.add_mul_div_left _ _ (by decide),add_comm]
  rw [he]
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

variable [CharP K 2] [FiniteDimensional K E]

theorem Regular.moving_upper (r : Regular A P n) :
    ∃ B : Series K (LinearMap.range P),
      finrank K (LinearMap.range P) ≤ finrank K E - 1 ∧
      Equivalent (join A B) (join (bump A) (bump B)) ∧
      Equivalent (join A (bump B)) (join (bump A) B) := by
  obtain ⟨B,_,hb⟩ := r.compress
  refine ⟨B,?_,(r.first_exchange hb).symm,(r.second_exchange hb).symm⟩
  by_cases he : 0 < finrank K E
  · exact Nat.le_sub_one_of_lt (r.smaller he)
  have h := (LinearMap.range P).finrank_le
  omega

theorem Regular.fixed_upper (r : Regular A P n) :
    ∃ (F : Type v) (_ : AddCommGroup F) (_ : Module K F) (_ : FiniteDimensional K F)
      (B : Series K F), finrank K F ≤ finrank K E * (finrank K E - 1) / 2 ∧
        Equivalent (join A B) (join (bump A) B) := by
  generalize hd : finrank K E = d
  induction d using Nat.strong_induction_on generalizing E with
  | ind d ih =>
    by_cases hz : 0 < finrank K E
    · obtain ⟨B,hb,he⟩ := r.compress
      have hm := r.smaller hz
      obtain ⟨F,a,b,c,C,hf,hc⟩ := ih _ (hm.trans_eq hd) hb rfl
      refine ⟨LinearMap.range P × F,inferInstance,inferInstance,inferInstance,
        join B C,?_,append_exchange (r.first_exchange he) hc⟩
      rw [finrank_prod]
      exact (Nat.add_le_add_left hf _).trans (triangular_step (hm.trans_eq hd))
    have hz' : finrank K E = 0 := Nat.eq_zero_of_not_pos hz
    have hs := finrank_zero_iff.mp hz'
    have hh : bump A = A := by
      funext j
      refine LinearMap.ext fun x => ?_
      rw [Subsingleton.elim x 0,map_zero,map_zero]
    rw [hh]
    exact ⟨E,inferInstance,inferInstance,inferInstance,A,by omega,
      LinearEquiv.refl K _,fun _ _ _ => rfl⟩

end
end PhasePrices.Chain
