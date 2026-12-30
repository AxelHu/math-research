module

public import PriceDepth.Target

/-! Lifting each joint weight, including the terms with an empty slot. -/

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


theorem paid_part (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hw : w ∈ (E).part (tags p K) n τ)
    (hz : ∀ i, push O (axes b (readings L m i)) w = 0) :
    ∃ z ∈ aug O (Fin (b+(p-1)) → G) ^ (n+(p-1)),
      (∀ i, push O (axes (b+(p-1)) (readings L m i)) z = 0) ∧
      polar O (b+(p-1)) z = Witt.carry p K • polar O b w := by
  by_cases hx : ∃ X : Fin b → Paint (Fin m) a, tags p K X = τ ∧ ∀ j, 0 < len (X j)
  · obtain ⟨X,rfl,hx'⟩ := hx
    obtain ⟨B,hB⟩ := array_root ha X
    have hc : b ≤ len (∑ j, B j) := by
      rw [len_sum]
      have h : ∑ _ : Fin b, 1 ≤ ∑ j, len (B j) :=
        sum_le_sum fun j _ => (hB _ rfl j).nonempty (hx' j)
      simpa using h
    obtain ⟨S,hs,hS⟩ := paid_slot (V:=V) (n:=n) L ha hb hc
    have ht : Lifts (n+(p-1)) (readings L m) (target p K S)
        (Witt.carry p K • polar O b w) := by
      refine (E).by_part (tags p K) (P := fun y =>
          Lifts (n+(p-1)) (readings L m) (target p K S) (Witt.carry p K • polar O b y))
        ?_ (by rw [map_zero,smul_zero]; exact Lifts.zero ..) ?_ ?_ hw
      · intro Y hy he y hf
        rcases fuse _ _ hf with hv | ⟨_,hy'⟩
        · rw [hv,smul_zero]
          exact Lifts.zero ..
        rw [array_len] at hy
        exact hS _ _ hy' (merge_covers (hB _ he)) hy
      · intro v y hv hy
        rw [map_add,smul_add]
        exact hv.add hy
      · intro c y hy
        rw [polar_scale,smul_comm]
        exact hy.smul c
    exact ht.balance (fun i => by rw [push_scale,polar_push,hz,map_zero,smul_zero])
      (target_faithful hs)
  have he : polar O b w = 0 := by
    refine (E).by_part (tags p K) (P := fun y => polar O b y = 0)
      ?_ (map_zero _) ?_ ?_ hw
    · intro Y _ hY v hv
      exact (fuse Y v hv).resolve_right (fun h => hx ⟨Y,hY,h.1⟩)
    · intro v y hv hy
      rw [map_add,hv,hy,add_zero]
    · intro c y hy
      rw [polar_scale,hy,smul_zero]
  exact ⟨0,zero_mem _,fun _ => map_zero _,by rw [he,smul_zero,map_zero]⟩

end PhasePrices.Depth
