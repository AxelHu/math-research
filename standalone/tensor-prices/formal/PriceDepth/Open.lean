module

public import PriceStages.Translate

/-! Opening an arbitrary root at a cost of one carry. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Depth

open PhasePrices.Fiber Finset PhasePrices.Spectrum PhasePrices.Polar AddMonoidAlgebra

variable {p a m n r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K]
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
variable {c : Fin m} {i j : Fin a}


theorem open_one {T : Marks a} (h : Above p M (T + mark i 1)) :
    ∃ j R, M = R + mark j 1 ∧ Above p (R + mark (j-1) p) (T + mark (i-1) p) := by
  have hp' := hp.out.one_lt
  rcases (h.bound i).eq_or_lt with he|hl
  · obtain ⟨R,hr,hs⟩ := h.singleton hp' he.symm rfl
    exact ⟨i,R,hr,hs _ (.refl ..)⟩
  have hm := h.pos hp' (by simp)
  obtain ⟨j,hj⟩ : ∃ j, 0 < M j := by
    by_contra! hn
    have he : M = 0 := funext fun t => Nat.eq_zero_of_le_zero (hn t)
    simp [he] at hm
  obtain ⟨R,hR⟩ := peel hj
  have hr := h.lift hp' rfl hl
  rw [hR] at hr
  exact ⟨j,R,hR,((Above.refl p R).add (above_split hp' j)).trans hr⟩

theorem open_color {T : Paint (Fin m) a} (h : Covers p X (T + dye c (mark i 1))) :
    ∃ j R, X = R + dye c (mark j 1) ∧
      Covers p (R + dye c (mark (j-1) p)) (T + dye c (mark (i-1) p)) := by
  have hc := h c
  rw [Pi.add_apply,dye_self] at hc
  obtain ⟨j,W,hw,hh⟩ := open_one hc
  obtain ⟨R,hr,hw'⟩ := remove_color hw
  refine ⟨j,R,hr,fun d => ?_⟩
  by_cases hd : d=c
  · simpa [hd,hw'] using hh
  · simpa [hr,hd] using h d

end PhasePrices.Depth
