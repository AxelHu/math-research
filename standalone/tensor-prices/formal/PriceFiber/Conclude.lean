module

public import PriceFiber.Joint
public import PriceDescent.Bridge
public import PriceDescent.Gap
public import PriceDescent.Degree

/-! Filtered lifting over the integers and consequences for phases. -/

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
variable [Fintype V] [Fintype ι] [Nonempty ι]
variable {Z : Type*} [AddCommGroup Z] [IsDivisibleBy Z ℕ]
variable (f₀ : (Fin m → V) → Z)


omit hp [CharP K p] [NeZero a] in
theorem card_letter (V : Type*) [AddCommGroup V] [Module K V] [Fintype V] (m : ℕ)
    (ha : Fintype.card K = p^a) : ∃ s : ℕ, Fintype.card (Fin m → V) = p^s := by
  refine ⟨a * Module.finrank K (Fin m → V),?_⟩
  rw [Module.card_eq_pow_finrank (K:=K),ha,pow_mul]

theorem degree_limit (ha : Fintype.card K = p^a) (hn : 0 < n)
    (hl : ∀ s, n ≤ s → Long p r (Fin m) a s)
    (hf : Local (fun i => axes (r+1) (readings L m i)) (dd (r+1) f₀)) :
    ∃ h, Local (readings L m) h ∧ DegreeLT n (f₀-h) := by
  refine witt_relative_degree (p:=p) K (readings L m)
    (card_letter V m ha) ?_ f₀ hf
  intro x hx hb
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨z,_,hz,he⟩ := letter_total L ha hn (power_change (Int.castRingHom O) hx)
    (fun i => by rw [← push_change,hb,map_zero]) hl
  exact ⟨z,hz,he⟩

theorem degree_gap (ha : Fintype.card K = p^a) (hn : 0 < n)
    (hl : Long p r (Fin m) a n)
    (hf : Local (fun i => axes (r+1) (readings L m i)) (dd (r+1) f₀))
    (hrep : ∃ h, Local (readings L m) h ∧ DegreeLT (n+1) (f₀-h)) :
    ∃ h, Local (readings L m) h ∧ DegreeLT n (f₀-h) := by
  refine witt_relative_gap (p:=p) K (readings L m)
    (card_letter V m ha) ?_ f₀ hf hrep
  intro x hx hb
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact letter_gap L ha hn (power_change (Int.castRingHom O) hx)
    (fun i => by rw [← push_change,hb,map_zero]) hl

theorem drop_gap (ha : Fintype.card K = p^a) (hb : 0 < b) (hn : 0 < n)
    (hl : b ≤ n → n ≡ b [MOD p-1] → Room p b (Fin m) a b n)
    (hnext : ∃ g, Local (fun i => axes (b+1) (readings L m i)) g ∧
      DegreeLT n (dd (b+1) f₀-g))
    (hrep : ∃ g, Local (fun i => axes b (readings L m i)) g ∧
      DegreeLT (n+1) (dd b f₀-g)) :
    ∃ g, Local (fun i => axes b (readings L m i)) g ∧ DegreeLT n (dd b f₀-g) := by
  refine witt_joint_gap (p:=p) K (readings L m) (card_letter V m ha) hn ?_ f₀ hnext hrep
  intro x hx hz
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [polar_change]
  exact split_joint L ha hb hn (power_change (Int.castRingHom O) hx)
    (fun i => by rw [← push_change,hz,map_zero]) hl

end PhasePrices.Fiber
