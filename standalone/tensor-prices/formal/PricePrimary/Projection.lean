module

public import PriceDepth.Single

/-! A two-coordinate prime-field rectangle inside any enlarged frame. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Primary

open Finset PhasePrices.Polar PhasePrices.Attain PhasePrices.Depth PhasePrices.Stages
open scoped Classical

variable {p a m k n : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {X : Type*} [Fintype X]
variable {S : Finset (X → K)} {T : Finset (X ⊕ Fin 2 → K)}
local notation "G" => Fin m → X ⊕ Fin 2 → K
local notation "U" => readings m T
local notation "d" => 2 + k * (p-1)


theorem choose_scalar : ∃ u : K →+ ZMod p, u 1 = 1 := by
  let _ := Module.compHom K (ZMod.castHom (dvd_refl p) K)
  let b := Module.finBasis (ZMod p) K
  obtain ⟨i,hi⟩ : ∃ i, (b.repr 1) i ≠ 0 := by
    by_contra! h
    simpa [h] using b.sum_repr 1
  exact ⟨((b.repr 1 i)⁻¹ • b.coord i).toAddMonoidHom,inv_mul_cancel₀ hi⟩

variable [NeZero m]

def paired (u : K →+ ZMod p) : (Fin m → X ⊕ Fin 2 → K) →+ (ZMod p × ZMod p) :=
  (u.comp (rightCoord 0)).prod (u.comp (rightCoord 1))

omit [Fintype X] [Fintype K] [CharP K p] in
theorem paired_test (u : K →+ ZMod p) (hu : u 1 = 1) :
    axes 2 (paired (m:=m) (X:=X) u) rightAxis = ![(1,0),(0,1)] := by
  funext i
  fin_cases i <;> simp [paired,axes,right_coord_axis,hu]

end PhasePrices.Primary
