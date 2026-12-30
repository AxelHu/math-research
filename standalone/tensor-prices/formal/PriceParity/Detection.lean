module
public import PriceParity.Routes
public import PriceParity.Central

@[expose] public section

/-!
# Passing from a scalar polarization test to arbitrary alphabets

Only scalar second-difference injectivity is used. For a prime
field this follows here from the project theorem on polarization.
The extension-field scalar case remains a separate input.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def ScalarDetection (L : J → I → K) : Prop :=
  ∀ f : Phase I K,
    Polar.Local (fun j => Polar.axes 2 (read (X := K) L j).toAddMonoidHom) (Polar.dd 2 f) →
      Polar.Local (fun j => (read (X := K) L j).toAddMonoidHom) f

theorem prime_detection {p : ℕ} [Fact p.Prime] {M : J → I → ZMod p}
    (hm : Function.Injective (LinearMap.pi (read (X := ZMod p) M))) :
    ScalarDetection M := by
  classical
  intro f
  exact (Polar.second_iff (read M) hm f).mp

structure Vanishing (L : J → I → K) (f : Phase I X) : Prop where
  act : ∀ {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X), polar f x y = 0

lemma Vanishing.add {f : Phase I X} (h : Vanishing L f) :
    ∀ x y : Route L U X, val f (x+y) = val f x + val f y := by
  intro x y
  have hh := h.act x y
  rwa [polar,sub_sub,sub_eq_zero] at hh

lemma Vanishing.pre {f : Phase I X} (h : Vanishing L f) (S : Y →ₗ[K] X) :
    Vanishing L (fun w => f (fun i => S (w i))) := by
  constructor
  intro W _ _ x y
  have he := h.act (post S x) (post S y)
  rw [polar,← map_add] at he
  exact he

lemma ScalarDetection.zero (h : ScalarDetection L) {f : Phase I K} (hf : Vanishing L f) :
    cls L f = 0 := by
  let U := Fin 2 → K
  let p (r : Fin 2) : U →ₗ[K] K := LinearMap.proj r
  let x (r : Fin 2) : Route L U K := post (p r) (identity L)
  let d : Phase I U := fun w => f (fun i => w i 0 + w i 1) -
    f (fun i => w i 1) - f (fun i => w i 0) + f 0
  have hd : cls L d = 0 := by
    have ha : cls L d = val f (x 0 + x 1) - val f (x 1) - val f (x 0) +
        val (fun _ : I → U => f 0) (identity L) := by
      unfold val
      rw [← map_sub,← map_sub,← map_add]
      rfl
    rw [ha,hf.add,val_const,add_sub_cancel_right,sub_self,add_zero]
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff (N := localPhases L U) d).mp hd
  refine (QuotientAddGroup.eq_zero_iff (N := localPhases L K) f).mpr (h f ?_)
  refine ⟨a,fun w => ?_⟩
  let v : I → U := fun i r => w r i
  have he (j : J) : Polar.axes 2 (read (X := K) L j).toAddMonoidHom w = read L j v := by
    funext r
    exact read_linear L j (p r) v
  rw [Polar.dd,Fin.prod_univ_two,Polar.eval_pair]
  simp only [he]
  exact ha v

theorem ScalarDetection.detect [FiniteDimensional K X] (h : ScalarDetection L)
    {f : Phase I X} (hf : Vanishing L f) : cls L f = 0 := by
  let b := finBasis K X
  let a (i : Fin (finrank K X)) : K →ₗ[K] X := LinearMap.id.smulRight (b i)
  let x (i : Fin (finrank K X)) : Route L X K := post (b.coord i) (identity L)
  have hr : ∑ i, post (a i) (x i) = identity L := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext w j
    rw [Finset.sum_apply,Finset.sum_apply]
    exact b.sum_repr (w j)
  let e : Route L X X →+ Values L X := AddMonoidHom.mk' (val f) hf.add
  change e (identity L) = 0
  rw [← hr,map_sum]
  refine sum_eq_zero fun i _ => ?_
  exact pull_zero (h.zero (hf.pre (a i))) (x i)

lemma ScalarDetection.identify [FiniteDimensional K X] (h : ScalarDetection L)
    {f g : Phase I X}
    (he : ∀ {W : Type u} [AddCommGroup W] [Module K W] (x y : Route L W X),
      polar f x y = polar g x y) : cls L f = cls L g := by
  rw [← sub_eq_zero,← map_sub]
  apply h.detect
  constructor
  intro W _ _ x y
  have hh := he x y
  simp only [polar,val_sub]
  rw [show val f (x+y) = val g (x+y) - val g x - val g y + val f y + val f x by
    rw [← show val f (x+y) - val f x - val f y =
      val g (x+y) - val g x - val g y from hh]
    abel]
  abel

end
end PhasePrices.Parity
