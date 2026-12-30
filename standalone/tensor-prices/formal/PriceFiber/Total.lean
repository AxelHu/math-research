module

public import PriceFiber.Extra

/-! Balanced monomials above the bound admit a common lift. -/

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


theorem letter_total (ha : Fintype.card K = p^a) (hn : 0 < n)
    (hu : u ∈ aug O G ^ n) (hb : ∀ i, push O (readings L m i) u = 0)
    (hl : ∀ s, n ≤ s → Long p r (Fin m) a s) :
    ∃ z ∈ aug O (Fin (r+1) → G) ^ n, (∀ i, push O (axes (r+1) (readings L m i)) z = 0) ∧
      polar O (r+1) z = u := by
  classical
  obtain ⟨v,hv,hw⟩ := (D).split (readings L m) (tag p K) test (letter_eig L)
    (letter_gen ha hn hu) hb
  choose z hz h₁ h₂ using fun t => letter_part L ha hn (hw t).1 (hw t).2
    (fun _ hl' _ => hl _ hl')
  refine ⟨∑ t, z t,Submodule.sum_mem _ fun t _ => hz t,fun i => ?_,?_⟩
  · rw [map_sum]
    exact sum_eq_zero fun t _ => h₁ t i
  · rw [map_sum]
    exact (sum_congr rfl (fun t _ => h₂ t)).trans hv

theorem letter_gap_part (ha : Fintype.card K = p^a) (hn : 0 < n)
    (hu : u ∈ (D).part (tag p K) n t) (hb : ∀ i, push O (readings L m i) u = 0)
    (hl : Long p r (Fin m) a n) :
    ∃ z : Table O (Fin (r+1) → G), (∀ i, push O (axes (r+1) (readings L m i)) z = 0) ∧
      u - polar O (r+1) z ∈ aug O G ^ (n+1) := by
  by_cases h : ∃ X : Paint (Fin m) a, len X = n ∧ tag p K X = t
  · obtain ⟨X,hx,rfl⟩ := h
    obtain ⟨B,hB⟩ := letter_root ha X
    have hm := (hB X rfl).residue hp.out.one_lt
    rw [hx] at hm
    obtain ⟨z,_,hz,he⟩ := letter_part L ha hn hu hb
      (fun Y hY he => hl.tail hY (hm.symm.trans ((hB Y he).residue hp.out.one_lt)))
    exact ⟨z,hz,by rw [he,sub_self]; exact zero_mem _⟩
  refine ⟨0,fun _ => map_zero _,?_⟩
  rw [map_zero,sub_zero]
  refine (D).all_high _ letter_power hu ?_
  intro X hx he
  rw [letter_len] at hx ⊢
  exact lt_of_le_of_ne hx (fun e => h ⟨X,e.symm,he⟩)

theorem letter_gap (ha : Fintype.card K = p^a) (hn : 0 < n)
    (hu : u ∈ aug O G ^ n) (hb : ∀ i, push O (readings L m i) u = 0)
    (hl : Long p r (Fin m) a n) :
    ∃ z : Table O (Fin (r+1) → G), (∀ i, push O (axes (r+1) (readings L m i)) z = 0) ∧
      u - polar O (r+1) z ∈ aug O G ^ (n+1) := by
  classical
  obtain ⟨v,hv,hw⟩ := (D).split (readings L m) (tag p K) test (letter_eig L)
    (letter_gen ha hn hu) hb
  choose z hz h₁ using fun t => letter_gap_part L ha hn (hw t).1 (hw t).2 hl
  refine ⟨∑ t, z t,fun i => ?_,?_⟩
  · rw [map_sum]
    exact sum_eq_zero fun t _ => hz t i
  · rw [← hv,map_sum,← sum_sub_distrib]
    exact Submodule.sum_mem _ fun t _ => h₁ t

end PhasePrices.Fiber
