module
public import PriceParity.Double

@[expose] public section

/-!
# The linear substitution and both copies of the phase

The two polarizations agree on every test after applying the
explicit bijection to the input word. The triangular recovery
of the word is checked independently of all phase identities.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

abbrev Triple (X Y : Type*) := (X × X) × Y

section
variable (A : End K X) (C : X →ₗ[K] Y) (D : Y →ₗ[K] X) (F : End K X)

def delta : Triple X Y →ₗ[K] X where
  toFun v := A v.1.1 + D v.2 + F (v.1.1 + v.1.2)
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel
  map_smul' a v := by simp [← smul_add]

def shear : End K (Triple X Y) where
  toFun v := ((v.1.1 + delta A D F v,v.1.2 + delta A D F v),
    v.2 + C (v.1.1+v.1.2))
  map_add' v w := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> abel
  map_smul' a v := by ext <;> simp [← smul_add]

variable [CharP K 2]

lemma char_two (K : Type*) [Field K] [CharP K 2] [Module K X] (x : X) : x + x = 0 := by
  rw [← two_smul K x,show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2,zero_smul]

lemma shear_sum (v : Triple X Y) :
    (shear A C D F v).1.1 + (shear A C D F v).1.2 = v.1.1 + v.1.2 := by
  change v.1.1 + delta A D F v + (v.1.2 + delta A D F v) = _
  rw [add_add_add_comm,char_two (K := K),add_zero]

lemma shear_injective (ha : IsUnit (1+A)) : Function.Injective (shear A C D F) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨⟨x,y⟩,t⟩ he
  have hu : x + y = 0 := by
    have hh := shear_sum A C D F ((x,y),t)
    rw [he] at hh
    exact hh.symm.trans (zero_add _)
  have ht : t + C (x+y) = 0 := congrArg Prod.snd he
  rw [hu,map_zero,add_zero] at ht
  have hx : x + (A x + D t + F (x+y)) = 0 := congrArg (fun v => v.1.1) he
  rw [hu,ht,map_zero,map_zero,add_zero,add_zero] at hx
  have hz : x = 0 := ((End.isUnit_iff _).mp ha).1 (hx.trans (map_zero _).symm)
  rw [hz,zero_add] at hu
  rw [hz,hu,ht]
  rfl

def shearEquiv [Finite X] [Finite Y] (ha : IsUnit (1+A)) : Triple X Y ≃ₗ[K] Triple X Y :=
  LinearEquiv.ofBijective _
    (Finite.injective_iff_bijective.mp (shear_injective A C D F ha))

end

def doubled (f : Phase I X) (b : Phase I Y) : Phase I (Triple X Y) :=
  together (together f f) b

lemma polar_doubled (f : Phase I X) (b : Phase I Y) (x y : Route L U (Triple X Y)) :
    polar (doubled f b) x y =
      polar f (fst (fst x)) (fst (fst y)) + polar f (snd (fst x)) (snd (fst y)) +
      polar b (snd x) (snd y) := by
  rw [doubled,polar_together,polar_together]

variable {f g : Phase I X} {b : Phase I Y} {A F R : End K X}
    {C : X →ₗ[K] Y} {D : Y →ₗ[K] X}

theorem shear_polar [CharP K 2] (h₁ : Bilateral L f g A)
    (h : Represents L f b A C D F R) (x y : Route L U (Triple X Y)) :
    polar (doubled f b) (post (shear A C D F) x) (post (shear A C D F) y) =
      polar (doubled g b) x y := by
  rw [polar_doubled,polar_doubled]
  exact double_polar h₁ h (fst (fst x)) (snd (fst x)) (fst (fst y))
    (snd (fst y)) (snd x) (snd y)

end
end PhasePrices.Parity
