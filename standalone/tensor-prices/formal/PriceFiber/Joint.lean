module

public import PriceFiber.Total

/-! Splitting a filtered relation on b arguments into a lift and a deeper relation. -/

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


theorem split_part (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hw : w ∈ (E).part (tags p K) n τ)
    (hz : ∀ i, push O (axes b (readings L m i)) w = 0)
    (hl : b ≤ n → n ≡ b [MOD p-1] → Room p b (Fin m) a b n) :
    ∃ z ∈ aug O (Fin (b+1) → G) ^ n, (∀ i, push O (axes (b+1) (readings L m i)) z = 0) ∧
      ∃ y ∈ aug O (Fin b → G) ^ (n+1), (∀ i, push O (axes b (readings L m i)) y = 0) ∧
        polar O b w = polar O (b+1) z + polar O b y := by
  by_cases h : ∃ X : Fin b → Paint (Fin m) a, len (∑ j, X j) = n ∧ tags p K X = τ
  · obtain ⟨X,hx,rfl⟩ := h
    obtain ⟨z,hz',hh,he⟩ := array_part L ha hb X hx hw hz hl
    exact ⟨z,hz',hh,0,zero_mem _,fun _ => map_zero _,by rw [he,map_zero,add_zero]⟩
  refine ⟨0,zero_mem _,fun _ => map_zero _,w,?_,hz,by rw [map_zero,zero_add]⟩
  refine (E).all_high _ array_power hw ?_
  intro X hx he
  rw [array_len] at hx ⊢
  exact lt_of_le_of_ne hx (fun e => h ⟨X,e.symm,he⟩)

theorem split_joint (ha : Fintype.card K = p^a) (hb : 0 < b) (hn : 0 < n)
    (hw : w ∈ aug O (Fin b → G) ^ n)
    (hz : ∀ i, push O (axes b (readings L m i)) w = 0)
    (hl : b ≤ n → n ≡ b [MOD p-1] → Room p b (Fin m) a b n) :
    ∃ z ∈ aug O (Fin (b+1) → G) ^ n, (∀ i, push O (axes (b+1) (readings L m i)) z = 0) ∧
      ∃ y ∈ aug O (Fin b → G) ^ (n+1), (∀ i, push O (axes b (readings L m i)) y = 0) ∧
        polar O b w = polar O (b+1) z + polar O b y := by
  classical
  obtain ⟨v,hv,h⟩ := (E).split (fun i => axes b (readings L m i)) (tags p K)
    tests (array_eig L) (array_gen ha hn hw) hz
  choose z hz' h₁ y hy h₂ h₃ using fun t => split_part L ha hb (h t).1 (h t).2 hl
  refine ⟨∑ t, z t,Submodule.sum_mem _ fun t _ => hz' t,fun i => ?_,∑ t, y t,
    Submodule.sum_mem _ fun t _ => hy t,fun i => ?_,?_⟩
  · rw [map_sum]
    exact sum_eq_zero fun t _ => h₁ t i
  · rw [map_sum]
    exact sum_eq_zero fun t _ => h₂ t i
  · rw [← hv,map_sum,map_sum,map_sum,← sum_add_distrib]
    exact sum_congr rfl fun t _ => h₃ t

end PhasePrices.Fiber
