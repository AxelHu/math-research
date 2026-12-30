module
public import PriceFrame.Rows
public import PriceTransfer.Kernel

@[expose] public section

/-!
# Splitting the physical coordinates into levels

Every slot is assigned a level. Each level is split into retained
slots and a discarded complementary block. The inverse coordinate
formula uses evaluation on a single nonzero letter.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer

variable {I : Type} {J X W : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [AddCommGroup X] [Fintype X] [AddCommGroup W] [Fintype W]
    {t : I → J} (Q : ∀ j, Finset (band t j))

abbrev Grouped (Q : ∀ j, Finset (band t j)) (W : Type*) (j : J) :=
  (↥(Q j) → W) × (↥((Q j)ᶜ : Finset (band t j)) → W)

def groupSlots (W : Type*) [AddCommGroup W] [Fintype W] :
    (I → W) ≃+ (∀ j, Grouped Q W j) := by
  let f : (I → W) →+ (∀ j, Grouped Q W j) :=
    AddMonoidHom.mk' (fun a j => (fun i => a i.val.val, fun i => a i.val.val))
      (fun _ _ => rfl)
  refine AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro a b he
    funext i
    let u : band t (t i) := ⟨i,by simp [band]⟩
    by_cases hi : u ∈ Q (t i)
    · exact congrFun (congrArg Prod.fst (congrFun he (t i))) ⟨u,hi⟩
    · exact congrFun (congrArg Prod.snd (congrFun he (t i))) ⟨u,mem_compl.mpr hi⟩
  · have hs (j : J) : Fintype.card (Grouped Q W j) = Fintype.card W ^ (band t j).card := by
      unfold Grouped
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ← pow_add, Fintype.card_coe,
        Fintype.card_coe, card_compl, Nat.add_sub_of_le (card_le_univ _), Fintype.card_coe]
    rw [Fintype.card_fun, Fintype.card_pi]
    simp_rw [hs]
    rw [prod_pow_eq_pow_sum]
    simp [band, sum_card_fiberwise_eq_card_filter]

def grouped (x : X ≃+ (I → W)) := x.trans (groupSlots Q W)

omit [Fintype X] in
lemma grouped_value (x : X ≃+ (I → W)) (z : X) (j : J) :
    grouped Q x z j =
      ((fun i : Q j => x z i.val.val), (fun i : ↥((Q j)ᶜ : Finset (band t j)) => x z i.val.val)) :=
  rfl

def modes (x : X ≃+ (I → W)) (ψ : Dual X) : I → Dual W :=
  (coordinates (A := fun _ => W) x).symm ψ

omit [LinearOrder J] [Fintype J] in
lemma modes_apply (x : X ≃+ (I → W)) (ψ : Dual X) (i : I) (v : W) :
    modes x ψ i v = ψ (x.symm (Pi.single i v)) := by
  have hh : (∑ j, pull (A := fun _ => W) x j (modes x ψ j)) = ψ :=
    (coordinates (A := fun _ => W) x).apply_symm_apply _
  have he := congrArg (fun χ : Dual X => χ (x.symm (Pi.single i v))) hh
  simp only [AddChar.sum_apply] at he
  rw [prod_eq_single_of_mem i (mem_univ _)] at he
  · change modes x ψ i (x (x.symm _) i) = _ at he
    rwa [x.apply_symm_apply, Pi.single_eq_same] at he
  intro j _ hj
  change modes x ψ j (x (x.symm _) j) = _
  rw [x.apply_symm_apply, Pi.single_eq_of_ne hj, AddChar.map_zero_eq_one]

def modeHom (x : X ≃+ (I → W)) (i : I) : Dual X →+ Dual W :=
  AddMonoidHom.mk' (fun ψ => modes x ψ i) (fun a b => by
    apply AddChar.ext
    intro v
    simp only [modes_apply,AddChar.add_apply])

lemma modes_outside (x : X ≃+ (I → W)) (j : J) (χ : Dual (Grouped Q W j))
    {i : I} (hi : t i ≠ j) :
    modes x (pull (grouped Q x) j χ) i = 0 := by
  apply AddChar.ext
  intro v
  rw [modes_apply]
  change χ (grouped Q x (x.symm _) j) = 1
  have hz (k : band t j) : k.val ≠ i :=
    fun he => hi (he ▸ (mem_filter.mp k.property).2)
  rw [grouped_value, x.apply_symm_apply]
  convert χ.map_zero_eq_one using 2
  exact Prod.ext (funext fun k => Pi.single_eq_of_ne (hz k.val) _)
    (funext fun k => Pi.single_eq_of_ne (hz k.val) _)

lemma modes_inside (x : X ≃+ (I → W)) (j : J) (χ : ↥(Q j) → Dual W)
    (ψ : Dual (↥((Q j)ᶜ : Finset (band t j)) → W)) (i : Q j) :
    modes x (pull (grouped Q x) j (puncturedDual (χ,ψ))) i.val.val = χ i := by
  apply AddChar.ext
  intro v
  rw [modes_apply]
  change puncturedDual (χ, ψ) (grouped Q x (x.symm _) j) = _
  have hs : (fun k : ↥((Q j)ᶜ : Finset (band t j)) =>
      Pi.single (M := fun _ : I => W) i.val.val v k.val.val) = 0 := by
    funext k
    exact Pi.single_eq_of_ne (fun h =>
      mem_compl.mp k.property ((Subtype.ext h : k.val = i.val).symm ▸ i.property)) _
  rw [block_eval (I := ↥(Q j)) (R := ↥((Q j)ᶜ : Finset (band t j)) → W), grouped_value, x.apply_symm_apply, prod_eq_single_of_mem i (mem_univ _)]
  · dsimp only
    rw [hs, AddChar.map_zero_eq_one, mul_one, Pi.single_eq_same]
  intro k _ hk
  dsimp only
  rw [Pi.single_eq_of_ne (show k.val.val ≠ i.val.val from
    fun h => hk (Subtype.ext (Subtype.ext h))), AddChar.map_zero_eq_one]

end
end PhasePrices.Frame
