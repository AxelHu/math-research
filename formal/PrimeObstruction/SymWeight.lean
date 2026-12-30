import PrimeObstruction.SymAverage
import CayleyGame.Pairs

/-! # Tracking the common exponent on the unmarked left letters -/

noncomputable section
namespace PrimeObstruction.Symmetric

open Sum Finset

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] {b : X}

def count (x : X) : FreeGroup (X ⊕ Y) →* Multiplicative ℤ :=
  FreeGroup.lift (fun a => Multiplicative.ofAdd (CayleyGame.delta (inl x) a))

lemma count_act (x : X) (g : Fix b) (w : FreeGroup (X ⊕ Y)) :
    count x (act g w) = count (g.val x) w := by
  suffices he : (count (Y := Y) x).comp (act g) = count (g.val x) from
    DFunLike.congr_fun he w
  apply FreeGroup.ext_hom
  rintro (i | y)
  · simp [act, turn, count, CayleyGame.delta, Equiv.symm_apply_eq]
  · simp [act, turn, count, CayleyGame.delta]

lemma count_right (x : X) (v : FreeGroup Y) :
    count x (FreeGroup.map inr v) = 1 := by
  suffices he : (count (Y := Y) x).comp (FreeGroup.map inr) = 1 from DFunLike.congr_fun he v
  apply FreeGroup.ext_hom
  intro i
  simp [count, CayleyGame.delta]

lemma count_reset (x : X) (τ : X ≃ Y) (w : FreeGroup (X ⊕ Y)) :
    count x (reset τ w) = 1 := by
  rw [reset, ← FreeGroup.map.comp, count_right]

lemma count_comm (x : X) {v : FreeGroup (X ⊕ Y)} (hv : v ∈ commutator (FreeGroup (X ⊕ Y))) :
    count x v = 1 :=
  MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker (count x) hv)

variable [Fintype X]

def Weight (b : X) (w : FreeGroup (X ⊕ Y)) : Prop :=
  ∃ j : ℕ, ∀ x, x ≠ b → count x w =
    Multiplicative.ofAdd (((Fintype.card X - 1).factorial : ℤ)^j)

lemma initial (b : X) : ∃ w : FreeGroup (X ⊕ Y), Weight b w := by
  refine ⟨((univ.erase b).toList.map fun x : X => FreeGroup.of (inl x)).prod, 0, ?_⟩
  intro x hx
  rw [map_list_prod, List.map_map, prod_map_toList]
  simp [count, CayleyGame.delta, apply_ite Multiplicative.ofAdd, hx]

lemma Weight.correct {w v : FreeGroup (X ⊕ Y)} (h : Weight b w)
    (hv : v ∈ commutator (FreeGroup (X ⊕ Y))) : Weight b (w*v) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun x hx => by rw [map_mul, count_comm x hv, mul_one, hj x hx]⟩

lemma Weight.average [Fintype (Fix b)] {w : FreeGroup (X ⊕ Y)} (h : Weight b w) (τ : X ≃ Y) :
    Weight b (average b τ w) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j+1, ?_⟩
  intro x hx
  have he (g : Fix b) : g.val x ≠ b :=
    fun eq => hx (g.val.injective (eq.trans (fix_apply g).symm))
  unfold Symmetric.average
  rw [map_list_prod, List.map_map, prod_map_toList]
  simp only [Function.comp_apply, map_mul, map_inv, count_reset, count_act, hj _ (he _),
    inv_one, mul_one, prod_const, card_univ, card_fix]
  apply Multiplicative.toAdd.injective
  simp [pow_succ, mul_comm]

end PrimeObstruction.Symmetric
