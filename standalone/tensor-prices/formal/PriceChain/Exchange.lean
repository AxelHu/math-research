module
public import PriceChain.Compress

@[expose] public section

/-!
# The two exchanges

On E × range P use (x,z) ↦ (x + Lx + z, P x + z), taking L = 0
or L = P. Both substitutions are verified in each degree of the
pencil. The same compressed auxiliary works in opposite directions.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {A : Series K E} {P : End K E} {n : ℕ}

def exchange (P L : End K E) : End K (E × LinearMap.range P) where
  toFun u := (u.1 + L u.1 + u.2.val,P.rangeRestrict u.1 + u.2)
  map_add' u v := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add] <;> abel
  map_smul' a u := by
    ext <;> simp [smul_add]

variable [FiniteDimensional K E]

lemma Regular.exchange_bijective (r : Regular A P n) (L : End K E)
    (hl : L = 0 ∨ L = P) : Function.Bijective (exchange P L) := by
  suffices hi : Function.Injective (exchange P L) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,z⟩ he
  have h₁ : x + L x + z.val = 0 := congrArg Prod.fst he
  have h₂ : P x + z.val = 0 := congrArg (fun u => u.2.val) he
  have hh : x + L x = P x := add_right_cancel (h₁.trans h₂.symm)
  have hx : x = 0 := by
    rcases hl with rfl|rfl
    · simp only [LinearMap.zero_apply,add_zero] at hh
      have hv (j : ℕ) : (P ^ j) x = x := by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,← hh]
      exact (hv n).symm.trans (r.terminated x n le_rfl)
    exact add_right_cancel (hh.trans (zero_add _).symm)
  rw [hx,map_zero,zero_add] at h₂
  exact Prod.ext hx (Subtype.ext h₂)

variable [CharP K 2]

lemma pair_exchange (a b c d e f : K) :
    a + b + (c + d) + (e + b + (c + f)) = a + e + (f + d) := by
  rw [show a + b + (c + d) + (e + b + (c + f)) =
    a + e + (f + d) + (b+b) + (c+c) by abel,
    CharTwo.add_self_eq_zero b,CharTwo.add_self_eq_zero c,add_zero,add_zero]

variable {B : Series K (LinearMap.range P)}

theorem Regular.first_exchange (r : Regular A P n)
    (h : ∀ j x y, B j (P.rangeRestrict x) (P.rangeRestrict y) = A (j+1) x y) :
    Equivalent (join (bump A) (bump B)) (join A B) := by
  let e := LinearEquiv.ofBijective _ (r.exchange_bijective 0 (.inl rfl))
  refine ⟨e,?_⟩
  rintro j ⟨x,z⟩ ⟨y,w⟩
  obtain ⟨u,rfl⟩ := image_surjective P z
  obtain ⟨v,rfl⟩ := image_surjective P w
  change A j (x + (0 : End K E) x + P u) (y + (0 : End K E) y + P v) +
    B j (P.rangeRestrict x + P.rangeRestrict u) (P.rangeRestrict y + P.rangeRestrict v) =
    bump A j x y + bump B j (P.rangeRestrict u) (P.rangeRestrict v)
  simp only [LinearMap.zero_apply,add_zero,bump_apply,map_add,LinearMap.add_apply,h,
    r.left,r.right]
  exact pair_exchange ..

theorem Regular.second_exchange (r : Regular A P n)
    (h : ∀ j x y, B j (P.rangeRestrict x) (P.rangeRestrict y) = A (j+1) x y) :
    Equivalent (join (bump A) B) (join A (bump B)) := by
  let e := LinearEquiv.ofBijective _ (r.exchange_bijective P (.inr rfl))
  refine ⟨e,?_⟩
  rintro j ⟨x,z⟩ ⟨y,w⟩
  obtain ⟨u,rfl⟩ := image_surjective P z
  obtain ⟨v,rfl⟩ := image_surjective P w
  change A j (x + P x + P u) (y + P y + P v) +
    bump B j (P.rangeRestrict x + P.rangeRestrict u) (P.rangeRestrict y + P.rangeRestrict v) =
    bump A j x y + B j (P.rangeRestrict u) (P.rangeRestrict v)
  simp only [bump_apply,map_add,LinearMap.add_apply,h,r.left,r.right]
  let t := A (j+1) x y + A (j+1+1) x y + A (j+1) u y + A (j+1+1) u y +
    A (j+1) x v + A (j+1+1) x v + A (j+1+1) u v
  calc
    _ = A j x y + A (j+1) x y + A (j+1) u v + (t + t) := by unfold t; abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

end
end PhasePrices.Chain
