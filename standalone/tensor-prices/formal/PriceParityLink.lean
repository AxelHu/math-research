module
public import PriceParity
public import PriceStages.Maximum

@[expose] public section

/-!
# Power parity and cycle reversal for spanning readouts over finite fields

Only joint injectivity of the linear scalar readouts is required at
the affine phase level. The scalar detection step specializes the
extension-field theorem to a one-dimensional alphabet.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Finite K]
    [Fintype I] [Fintype J] [Nonempty J] {L : J → I → K}
    (h : Function.Injective (LinearMap.pi (read (X := K) L)))

include h

theorem field_detection : ScalarDetection L := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨p,hp,a,hprime,ha⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hprime⟩
  have : NeZero a.val := ⟨a.ne_zero⟩
  intro f hf
  obtain ⟨g,hg⟩ := hf
  let r := read (X := K) L
  let F : (Fin 1 → I → K) → UnitAddCircle := fun x => f (x 0)
  have hj : Attain.Joint (Fiber.readings r 1) 2 F := by
    refine ⟨fun j w => g j (fun i => w i 0),fun w => ?_⟩
    have hw := hg (fun i => w i 0)
    rw [Polar.dd,Fin.prod_univ_two,Polar.eval_pair] at hw ⊢
    exact hw
  obtain ⟨v,hv⟩ := Stages.first_unchanged ha (L := r) h hj
  exact ⟨fun j x => v j (fun _ => x),fun w => hv (fun _ => w)⟩

variable {x y : States L} {m : ℕ}

theorem field_power (hm : 0 < m) :
    m • x = m • y ↔ if Even m then 2 • x = 2 • y else x = y :=
  phase_power (field_detection h) hm

theorem field_cycle (hm : 0 < m) (v : ℕ → States L) (hp : ∀ i, v (i+m) = v i) :
    (∀ i, x+v i = y+v (i+1)) ↔ ∀ i, x+v (i+1) = y+v i :=
  phase_cycle (field_detection h) hm v hp


end
end PhasePrices.Parity
