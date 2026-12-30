module
public import PriceParity.Join

@[expose] public section

/-!
# The phase of a hyperbolic pair

The hyperbolic plane is the actual mixed-difference function.
Its polarization is the sum of two cross terms. Two quadratic
copies add just the upper-left block in triangular coordinates.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def plane (f : Phase I X) : Phase I (X × X) :=
  fun w => f (fun i => (w i).1 + (w i).2) - f (fun i => (w i).1) - f (fun i => (w i).2)

lemma plane_val (f : Phase I X) (x : Route L U (X × X)) :
    val (plane f) x = polar f (fst x) (snd x) := by
  rw [val,polar,val,val,val,← map_sub,← map_sub]
  rfl

variable {f : Phase I X} {g : Phase I Y} {b : Phase I Z}

lemma Quadratic.central (hf : Quadratic L f) (x : Route L U X) : Central f x :=
  hf.act x

lemma Quadratic.plane_formula (hf : Quadratic L f) (x y : Route L U (X × X)) :
    polar (plane f) x y =
      polar f (fst x) (snd y) + polar f (snd x) (fst y) := by
  rw [polar,plane_val,plane_val,plane_val,fst_add,snd_add,
    hf.central (fst y),(hf.central (fst x)).split,(hf.central (fst y)).split,
    polar_symm f (fst y) (snd x)]
  abel

def triangle (K X Z : Type*) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z] : Triple X Z ≃ₗ[K] Triple X Z where
  toFun v := ((v.1.1 + v.1.2,v.1.2),v.2)
  invFun v := ((v.1.1 - v.1.2,v.1.2),v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by ext <;> simp [add_add_add_comm]
  map_smul' c v := by ext <;> simp [smul_add]

lemma triangular_polar [CharP K 2] (hf : Quadratic L f) (b : Phase I Z)
    (x y : Route L U (Triple X Z)) :
    polar (doubled f b) (post (triangle K X Z).toLinearMap x)
      (post (triangle K X Z).toLinearMap y) =
      polar f (fst (fst x)) (fst (fst y)) +
      polar (plane f) (fst x) (fst y) + polar b (snd x) (snd y) := by
  rw [polar_doubled,hf.plane_formula]
  have hh (u : Route L U (Triple X Z)) :
      fst (fst (post (triangle K X Z).toLinearMap u)) = fst (fst u) + snd (fst u) := rfl
  rw [hh,hh,polar_perturb (hf.central _) (hf.central _)]
  change _ + polar f (snd (fst x)) (snd (fst y)) + polar b (snd x) (snd y) = _
  rw [add_assoc (polar f (fst (fst x)) (fst (fst y)) + _),
    add_assoc (polar f (fst (fst x)) (snd (fst y))),
    (hf.central (snd (fst x))).double,add_zero]
  abel

lemma polar_linear (g : Phase I Y) (T : X →ₗ[K] Y) (x y : Route L U X) :
    polar (affine g T 0) x y = polar g (post T x) (post T y) := by
  simp only [polar,val_affine,show (fixed L 0 : Route L U Y) = 0 from rfl,add_zero,map_add]

lemma linear_congruence [FiniteDimensional K X] (hd : ScalarDetection L)
    (T : X ≃ₗ[K] Y) (he : ∀ {W : Type u} [AddCommGroup W] [Module K W]
      (x y : Route L W X), polar f x y = polar g (post T.toLinearMap x) (post T.toLinearMap y)) :
    AffineEq L f g := by
  refine ⟨T,0,hd.identify ?_⟩
  intro W _ _ x y
  rw [polar_linear,he x y]

end
end PhasePrices.Parity
