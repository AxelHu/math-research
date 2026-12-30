module

public import PriceDepth.Lift
public import PriceInfinite.Primary

/-! Contract a phase by p on any positive joint level. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open PhasePrices.Fiber Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
variable {X Y B : Paint (Fin m) a} {f g : Fin m → Table (WittVector p K) V}
variable {M N : Marks a} {x : Table (WittVector p K) V}
variable {b l : ℕ}
local notation "G" => Fin m → V
local notation "H" => Fin m → K
local notation "F" => Gen p K (V:=V) (a:=a)
variable {ι : Type*} (L : ι → V →ₗ[K] K)
local notation "A" => rays p a K V
local notation "D" => Products.columns (rays p a K V) m
local notation "E" => Products.columns (Products.columns (rays p a K V) m) b
variable {t : Tags (Fin m) K} {τ : Tags (Fin b × Fin m) K}
variable {u : Table (WittVector p K) (Fin m → V)}
variable {w : Table (WittVector p K) (Fin b → Fin m → V)}

variable [Fintype V] [Nonempty ι]
local notation "U" => readings L m

open PhasePrices.Attain PhasePrices.Stages
variable [Fintype ι] {φ : (Fin m → V) → UnitAddCircle}



theorem contract (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hf : AtMost (fun i => axes (b+(p-1)) (U i)) (dd (b+(p-1)) φ) (n+(p-1))) :
    AtMost (fun i => axes b (U i)) (dd b (p • φ)) n := by
  apply (representative_iff _ _).mpr
  intro v hv hz
  obtain ⟨z,hu,ht,he⟩ := integral_lift L ha hb (Nat.succ_pos _) hv hz
  rw [show n+1+(p-1) = n+(p-1)+1 by omega] at hu
  rw [eval_dd,eval_nsmul_phase,LinearMap.smul_apply,← map_nsmul,he,← eval_dd]
  exact (representative_iff _ _).mp hf z hu ht

theorem contract_joint (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hf : Joint U (b+(p-1)) φ) : Joint U b (p • φ) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  apply local_of_kills
  intro v hv
  have hu : v ∈ aug ℤ (Fin b → G) ^ 1 := by
    rw [pow_one,mem_aug,show (0 : (Fin b → G) →+ (Fin b → G)) =
      (0 : (Fin b → H) →+ (Fin b → G)).comp (axes b (U j)) by ext; simp,
      ← push_push,hv,map_zero]
  obtain ⟨z,_,ht,he⟩ := integral_lift L ha hb Nat.one_pos hu hv
  rw [eval_dd,eval_nsmul_phase,LinearMap.smul_apply,← map_nsmul,he,← eval_dd]
  exact observe_kills_local hf z ht

end PhasePrices.Depth
