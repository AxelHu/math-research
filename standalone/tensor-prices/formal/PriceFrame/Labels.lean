module
public import PriceFrame.Regroup

@[expose] public section

/-!
# Common quotients for vector-valued letters

The scalar relation code acts on each component of the letter
frequency in the same way. Surjectivity, the information sets and
the additive maps are all constructed explicitly.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer

variable {I D F : Type} [DecidableEq I] [Fintype I] [Field F]
    {W : Type*} [AddCommGroup W] {R : Submodule F (I → F)}
    (e : Dual W ≃+ (D → F))

namespace Cut

abbrev Label (P : Cut R) (D : Type) := D → ((↥P.Q → F) ⧸ puncture R P.Q)

def project (P : Cut R) : (↥P.Q → Dual W) →+ Label P D :=
  AddMonoidHom.mk' (fun w d => (puncture R P.Q).mkQ (fun i => e (w i) d))
    (fun a b => by
      funext d
      rw [Pi.add_apply, ← map_add]
      congr 1
      funext i
      rw [Pi.add_apply, map_add, Pi.add_apply]
      rfl)

theorem onto (P : Cut R) : Function.Surjective (P.project e) := by
  intro v
  choose a ha using fun d => (puncture R P.Q).mkQ_surjective (v d)
  refine ⟨fun i => e.symm (fun d => a d i), ?_⟩
  funext d
  change (puncture R P.Q).mkQ (fun i => e (e.symm (fun k => a k i)) d) = v d
  simpa only [e.apply_symm_apply] using ha d

theorem determines (P : Cut R) {B : Finset P.Q} (hb : Detects (puncture R P.Q) B)
    (x : ↥P.Q → Dual W) (hx : P.project e x = 0) (hz : ∀ i ∈ B, x i = 0) : x = 0 := by
  have he (d : D) : (fun i => e (x i) d) ∈ puncture R P.Q :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx d)
  funext i
  apply e.injective
  rw [Pi.zero_apply, map_zero]
  funext d
  exact congrFun (hb _ (he d) (fun j hj => by simp [hz j hj])) i

variable [Fintype W] [DecidableEq (Dual W)] {U V : Type*}
    [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]

def code (P : Cut R) [LinearOrder (↥P.Q)] [DecidableEq (P.Label D)]
    {p : Dual ((↥P.Q → W) × U) → P.Label D} {q : Dual ((↥P.Q → W) × V) → P.Label D}
    (hp : ∀ χ ψ, p (puncturedDual (χ, ψ)) = P.project e χ)
    (hq : ∀ χ ψ, q (puncturedDual (χ, ψ)) = P.project e χ) :
    Code p q :=
  Code.ofKernel (P.project e) (P.onto e) hp hq P.left P.right P.sep
    (P.size_left.trans P.size_right.symm) (P.determines e P.first) (P.determines e P.second)

end Cut

end
end PhasePrices.Frame
