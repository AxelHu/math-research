module

public import PricePrimary.Adjoin

/-! The exact order is witnessed by two directions missed jointly. -/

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
variable [NeZero m]

local notation "A₀" => axes m (restrictLeft (X:=X) (K:=K) 2)
local notation "A₁" => axes m (extendLeft (X:=X) (K:=K) 2)
variable {g : (Fin m → X → K) → UnitAddCircle} {h : ℕ → ℕ}
variable {w : (ZMod p × ZMod p) → UnitAddCircle} {u : K →+ ZMod p}
local notation "R₀" => paired (m:=m) (X:=X) u


omit [Fintype K] [CharP K p] in
theorem survives
    (hc : ∀ v ∈ T, Compatible S v) (hu : u 1 = 1)
    (hw : dd 2 (p^k • w) ![(1,0),(0,1)] ≠ 0) :
    ¬ Local U (p^k • (g ∘ A₀ + w ∘ R₀)) := by
  intro hs
  apply rectangle rightAxis (miss_axis (by decide : 2 ≤ 2) hc) _ (local_dd 2 hs)
  have he : p^k • (g ∘ A₀ + w ∘ R₀) = (p^k • g) ∘ A₀ + (p^k • w) ∘ R₀ := by
    rw [smul_add]; rfl
  rw [he,dd_sum_pair,Pi.add_apply,dd_pullback,dd_pullback]
  rw [dd_vanish (p^k • g) _ ⟨0,rfl⟩,zero_add]
  change dd 2 (p^k • w) (axes 2 R₀ rightAxis) ≠ 0
  rw [paired_test u hu]
  exact hw

omit [Fintype K] [CharP K p] [Fintype X] in
theorem point_bound (hg : ∀ x, p • g x = 0) (hw : p^(k+1) • w = 0) :
    p^(k+1) • (g ∘ A₀ + w ∘ R₀) = 0 := by
  funext x
  change p^(k+1) • (g (A₀ x) + w (R₀ x)) = 0
  rw [smul_add,show p^(k+1) • w (R₀ x) = 0 from congrFun hw _,add_zero,
      pow_succ,mul_smul,hg,smul_zero]

end PhasePrices.Primary
