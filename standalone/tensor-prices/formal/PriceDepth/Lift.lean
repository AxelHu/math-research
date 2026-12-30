module

public import PriceDepth.Integral

/-! One payment raises the integral slot and augmentation filtrations. -/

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



theorem integral_lift (ha : Fintype.card K = p^a) (hb : 0 < b) (hn : 0 < n)
    {v : Table ℤ (Fin b → G)} (hv : v ∈ aug ℤ (Fin b → G) ^ n)
    (hz : ∀ i, push ℤ (axes b (U i)) v = 0) :
    ∃ z ∈ aug ℤ (Fin (b+(p-1)) → G) ^ (n+(p-1)),
      (∀ i, push ℤ (axes (b+(p-1)) (U i)) z = 0) ∧
      p • polar ℤ b v = polar ℤ (b+(p-1)) z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu := power_change (Int.castRingHom O) hv
  obtain ⟨z,hz₁,hz₂,he⟩ := paid_table L ha hb hn hu (fun i => by
    rw [← push_change,hz,map_zero])
  apply descend U (card_letter V m ha) (by omega) (by omega) _ hz₁ hz₂
  · rw [map_nsmul,polar_change,he]
  · intro i
    rw [map_nsmul,polar_push,hz,map_zero,smul_zero]

end PhasePrices.Depth
