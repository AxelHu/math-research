module

public import PriceFiber.Shared

/-! A strict drop can occur only at a length with no common extra slot. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Fiber

open Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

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


theorem array_part (ha : Fintype.card K = p^a) (hb : 0 < b)
    (X : Fin b → Paint (Fin m) a) (hx : len (∑ j, X j) = n)
    (hw : w ∈ (E).part (tags p K) n (tags p K X))
    (hz : ∀ i, push O (axes b (readings L m i)) w = 0)
    (hl : b ≤ n → n ≡ b [MOD p-1] → Room p b (Fin m) a b n) :
    ∃ z ∈ aug O (Fin (b+1) → G) ^ n, (∀ i, push O (axes (b+1) (readings L m i)) z = 0) ∧
      polar O (b+1) z = polar O b w := by
  obtain ⟨B,hB⟩ := array_root ha X
  have active (Y : Fin b → Paint (Fin m) a) (he : tags p K Y = tags p K X) (hy : ∀ j, 0 < len (Y j)) :
      b ≤ len (∑ j, B j) := by
    rw [len_sum]
    have h : ∑ _ : Fin b, 1 ≤ ∑ j, len (B j) :=
      sum_le_sum fun j _ => (hB _ he j).nonempty (hy j)
    simpa using h
  by_cases hc : b ≤ len (∑ j, B j)
  · obtain ⟨S,hs,hS⟩ := last_slots hp.out.one_lt hb hc
    have h : Lifts n (readings L m) (target p K S) (polar O b w) := by
      refine (E).by_part (tags p K)
        (P := fun y => Lifts n (readings L m) (target p K S) (polar O b y))
        ?_ (by rw [map_zero]; exact Lifts.zero ..) ?_ ?_ hw
      · intro Y hy he y hf
        rcases fuse _ _ hf with hv | ⟨_,hy'⟩
        · rw [hv]
          exact Lifts.zero ..
        rw [array_len] at hy
        refine generate_lift L ha hs hy' hy (hS _ (merge_covers (hB _ he)) ?_)
        intro eq
        have h₀ := merge_covers (hB X rfl)
        have hm := h₀.residue hp.out.one_lt
        have hn := h₀.size_le hp.out.one_lt
        rw [hx,eq] at hm hn
        exact (hl hn hm.symm).more hy
      · intro v y hv hy
        rw [map_add]
        exact hv.add hy
      · intro c y hy
        rw [polar_scale]
        exact hy.smul c
    exact h.balance (fun i => by rw [polar_push,hz,map_zero]) (target_faithful hs)
  refine ⟨0,zero_mem _,fun _ => map_zero _,?_⟩
  rw [map_zero]
  symm
  refine (E).by_part (tags p K) (P := fun y => polar O b y = 0)
    ?_ (map_zero _) ?_ ?_ hw
  · intro Y _ he y hy
    exact (fuse Y y hy).resolve_right (fun h => hc (active Y he h.1))
  · intro v y hv hy
    rw [map_add,hv,hy,add_zero]
  · intro c y hy
    rw [polar_scale,hy,smul_zero]

end PhasePrices.Fiber
