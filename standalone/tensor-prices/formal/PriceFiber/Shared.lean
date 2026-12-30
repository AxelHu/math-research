module

public import PriceFiber.Fuse
public import PriceSpectrum.Tail

/-! Lifting a balanced weight class at sufficiently large degrees. -/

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


theorem generate_lift {S : Fin (r+1) → Paint (Fin m) a} (ha : Fintype.card K = p^a)
    (hs : ∀ j, 0 < len (S j)) (hu : (D).holds X u)
    (hl : n ≤ len X) (h : ∃ Y, Moves p r X Y ∧ Covers p Y (∑ j, S j)) :
    Lifts n (readings L m) (target p K S) u := by
  obtain ⟨Y,hY,hb⟩ := h
  obtain ⟨f,rfl,hf⟩ := hu
  refine move_lift L ha hY hf hl fun g hg => colored_lift L ha hs hg ?_ hb
  rwa [hY.length]

theorem letter_part (ha : Fintype.card K = p^a) (hn : 0 < n)
    (hu : u ∈ (D).part (tag p K) n t) (hb : ∀ i, push O (readings L m i) u = 0)
    (hl : ∀ X : Paint (Fin m) a, n ≤ len X → tag p K X = t → Long p r (Fin m) a (len X)) :
    ∃ z ∈ aug O (Fin (r+1) → G) ^ n, (∀ i, push O (axes (r+1) (readings L m i)) z = 0) ∧
      polar O (r+1) z = u := by
  by_cases hw : ∃ X : Paint (Fin m) a, n ≤ len X ∧ tag p K X = t
  · obtain ⟨X,hx,rfl⟩ := hw
    obtain ⟨B,hB⟩ := letter_root ha X
    obtain ⟨S,hs,hS⟩ := common_slots hp.out.one_lt r B
      ((hB _ rfl).nonempty (hn.trans_le hx))
    have h : Lifts n (readings L m) (target p K S) u := by
      refine (D).by_part (tag p K) (P := Lifts n (readings L m) (target p K S))
        ?_ (Lifts.zero ..) (fun _ _ => Lifts.add) (fun c _ h => h.smul c) hu
      intro Y hy he v hv
      rw [letter_len] at hy
      exact generate_lift L ha hs hv hy (hS _ (hB Y he) (hl Y hy he))
    exact h.balance hb (target_faithful hs)
  have hz : u = 0 := by
    refine (D).by_part (tag p K) (P := fun z => z = 0) ?_ rfl
      (by intros; simp_all only [add_zero]) (by intros; simp_all only [smul_zero]) hu
    intro X hx he v _
    rw [letter_len] at hx
    exact (hw ⟨X,hx,he⟩).elim
  exact ⟨0,zero_mem _,fun _ => map_zero _,by rw [map_zero,hz]⟩

end PhasePrices.Fiber
