module

public import PriceDepth.Axis
public import PriceSpike.Field
public import PriceSpike.Joint

/-! The last joint difference of a spike of any primary order. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open Finset AddMonoidAlgebra PhasePrices.Polar PhasePrices.Fiber

variable {K V ι : Type*} [Field K] [Fintype K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [Nonempty ι]
variable (L : ι → V →ₗ[K] K)
open scoped Classical

open PhasePrices.Stages PhasePrices.Attain PhasePrices.Spike
variable {p a m k : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "D" => a * Module.finrank K V * m
local notation "U" => readings L m


theorem prime_spike (ha : Fintype.card K = p^a) (hs : 2 ≤ Module.finrank K V)
    (hm : 0 < m) (hL : Function.Injective (fun x i => L i x))
    {φ : (Fin m → V) → UnitAddCircle} (hf : ¬ Local U φ)
    (b : Fin m → V) (t : UnitAddCircle) (ht : addOrderOf t = p) :
    ¬ Joint U (D * (p-1)) (spike b t) := by
  by_cases h : m = 1
  · subst m
    obtain ⟨e,he⟩ := missing L hL hf
    obtain ⟨s,w,r,hw⟩ := expose_direction L he
    rw [Module.finrank_eq_card_basis w,Fintype.card_fin]
    exact spike_one ha L w r hw b t ht
  exact spike_many ha L (Module.finBasis K V) hs (by omega) b t ht

end PhasePrices.Depth
