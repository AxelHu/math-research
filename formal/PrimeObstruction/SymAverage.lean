import PrimeObstruction.SymRank

/-!
# Averaging with an anchor on the right alphabet

The permutation of the left alphabet is contravariant. After a
change of assignment the factors in the average are reindexed by
right multiplication. This gives one derived step at every projection
where the reset agrees with the current assignment.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open Subgroup
open scoped commutatorElement

variable {X Y : Type*} {b : X} {w : FreeGroup (X ⊕ Y)}

def Invariant (b : X) (U : Subgroup (FreeGroup (X ⊕ Y))) [U.Normal]
    (w : FreeGroup (X ⊕ Y)) : Prop :=
  ∀ g : Fix b, QuotientGroup.mk' U (act g w) = QuotientGroup.mk' U w

lemma Invariant.mono {U V : Subgroup (FreeGroup (X ⊕ Y))} [U.Normal] [V.Normal]
    (h : Invariant b U w) (hle : U ≤ V) : Invariant b V w :=
  fun g => CayleyGame.quotient_mono hle (h g)

lemma invariant_kernel {p : X ⊕ Y → Y} :
    Invariant b (kernel p) w ↔ ∀ g : Fix b, FreeGroup.map p (act g w) = FreeGroup.map p w := by
  apply forall_congr'
  intro g
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, kernel,
    MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

def average (b : X) [Fintype (Fix b)] (τ : X ≃ Y) (w : FreeGroup (X ⊕ Y)) :=
  (Finset.univ.toList.map (fun g : Fix b => act g w * (reset τ w)⁻¹)).prod

variable [Fintype (Fix b)]

lemma Invariant.average {U : Subgroup (FreeGroup (X ⊕ Y))} [U.Normal]
    (h : Invariant b U w) (τ : X ≃ Y) : Invariant b U (average b τ w) := by
  intro g
  unfold Symmetric.average
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 2
  funext a
  simp only [Function.comp_apply, map_mul, map_inv, act_reset, act_mul, h (a*g), h a]

omit [Fintype (Fix b)] in
lemma comm_join (U : Subgroup (FreeGroup (X ⊕ Y))) (p : X ⊕ Y → Y) :
    ⁅U ⊔ kernel p, U ⊔ kernel p⁆ ≤ ⁅U,U⁆ ⊔ kernel p := by
  have hk : (kernel p).map (FreeGroup.map p) = ⊥ := Subgroup.map_eq_bot_iff _ |>.mpr le_rfl
  change _ ≤ _ ⊔ (FreeGroup.map p).ker
  rw [← Subgroup.map_le_map_iff, map_commutator, Subgroup.map_sup, hk, sup_bot_eq, map_commutator]

lemma advance {U : Subgroup (FreeGroup (X ⊕ Y))} [U.Normal] {p : X ⊕ Y → Y}
    {τ : X ≃ Y} (hτ : ∀ x, p (.inl x) = p (.inr (τ x)))
    (h : Invariant b (U ⊔ kernel p) w) :
    Invariant b (⁅U,U⁆ ⊔ kernel p) (average b τ w) := by
  let φ := fun g : Fix b => act g w
  let M := U ⊔ kernel p
  have hs : CayleyGame.Stable (Fix b) M φ 1 := by
    intro g
    simpa [φ, M] using h g
  have he (g : Fix b) : FreeGroup.map p (act g (average b τ w)) =
      FreeGroup.map p (CayleyGame.smooth (Fix b) φ 1 g) := by
    unfold average CayleyGame.smooth
    rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply, map_mul, map_inv, act_reset, act_mul, reset_eq hτ, φ,
      smul_eq_mul, act_one]
  let V := ⁅U,U⁆ ⊔ kernel p
  have hx (g : Fix b) : QuotientGroup.mk' V (act g (average b τ w)) =
      QuotientGroup.mk' V (CayleyGame.smooth (Fix b) φ 1 g) := by
    apply QuotientGroup.eq.mpr
    apply le_sup_right (a := ⁅U,U⁆) (b := kernel p)
    rw [kernel, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  intro g
  have hk := CayleyGame.advance (Fix b) hs (show (1 : Fix b) ∈ MulAction.orbit (Fix b) 1 from
    ⟨1, one_smul _ _⟩) g
  rw [smul_eq_mul, mul_one] at hk
  have h1 := hx 1
  rw [act_one] at h1
  exact (hx g).trans ((CayleyGame.quotient_mono (comm_join U p) hk).trans h1.symm)

end PrimeObstruction.Symmetric
