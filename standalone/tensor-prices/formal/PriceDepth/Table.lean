module

public import PriceDepth.Parts

/-! Multiplication by p raises the two filtrations simultaneously. -/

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


theorem paid_table (ha : Fintype.card K = p^a) (hb : 0 < b) (hn : 0 < n)
    (hw : w ∈ aug O (Fin b → G) ^ n)
    (hz : ∀ i, push O (axes b (readings L m i)) w = 0) :
    ∃ z ∈ aug O (Fin (b+(p-1)) → G) ^ (n+(p-1)),
      (∀ i, push O (axes (b+(p-1)) (readings L m i)) z = 0) ∧
      polar O (b+(p-1)) z = p • polar O b w := by
  classical
  obtain ⟨v,hv,h⟩ := (E).split (fun i => axes b (readings L m i)) (tags p K)
    tests (array_eig L) (array_gen ha hn hw) hz
  choose z hz' h₁ h₂ using fun t => paid_part L ha hb (h t).1 (h t).2
  obtain ⟨a',ha'⟩ := Witt.carry_unit (p:=p) (K:=K)
  refine ⟨(↑a'⁻¹ : O) • ∑ t, z t,Submodule.smul_of_tower_mem _ _
    (Submodule.sum_mem _ fun t _ => hz' t),fun i => ?_,?_⟩
  · rw [push_scale,map_sum,sum_eq_zero (fun t _ => h₁ t i),smul_zero]
  · rw [polar_scale,map_sum,sum_congr rfl (fun t _ => h₂ t),← Finset.smul_sum,← map_sum,
        hv,ha',← mul_smul,mul_left_comm,Units.inv_mul,mul_one,Nat.cast_smul_eq_nsmul]

end PhasePrices.Depth
