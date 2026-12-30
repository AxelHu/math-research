module

public import PriceDepth.Paid

/-! Common positions on b+p−1 slots after paying one carry. -/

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
variable {c : Fin m} {i j : Fin a}


theorem paid_slot (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hc : b ≤ len B) :
    ∃ S : Fin (b+(p-1)) → Paint (Fin m) a, (∀ j, 0 < len (S j)) ∧
      ∀ X u, (D).holds X u → Covers p X B → n ≤ len X →
        Lifts (n+(p-1)) (readings L m) (target p K S) (Witt.carry p K • u) := by
  obtain ⟨c,i,T,rfl⟩ := take_mark (hb.trans_le hc)
  let B' := T + dye c (mark (i-1) p)
  have hlen : b+(p-1) ≤ len B' := by
    simp only [B',len_add,len_dye,size_mark] at hc ⊢
    have := hp.out.one_lt
    omega
  generalize hs : b+(p-1) = l'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l' ≠ 0)
  obtain ⟨S,hS,hj⟩ := slots (r:=l) (B:=B') (by omega)
  refine ⟨S,hj,fun X u hu hB hn => ?_⟩
  obtain ⟨Y,⟨f,hf,hf'⟩,hY,hc'⟩ := paid_term ha hu hB
  rw [hf]
  exact colored_lift L ha hj (X:=Y) hf' (hY.symm ▸ Nat.add_le_add_right hn _)
    (hS ▸ (show Covers p Y B' from hc'))

end PhasePrices.Depth
