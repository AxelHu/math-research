module

public import PriceSpike.Blocks

/-! Each axis is assigned a group of its own slots. A center axis
contributes its packet. A noncenter contributes the difference of
its packet and the packet for its center, both using its own slots. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar PhasePrices.Witt AddMonoidAlgebra Finset
open scoped Classical

variable {p a d : ℕ} [hp : Fact p.Prime]
variable {K G H I : Type*} [Field K] [Fintype K]
  [AddCommGroup G] [AddCommGroup H] [Fintype I]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p

def centered {X : Type*} [Sub X] (c : I → I) (i : I) (f : I → X) : X :=
  if c i = i then f i else f i - f (c i)

def witness (p : ℕ) [Fact p.Prime] (u : I → K →+ G)
    (c : I → I) (e : I → Digits p a → Fin d) :
    Table (WittVector p K) (Fin d → G) :=
  ∏ i, centered c i (fun j => packet p (u j) (e i))

/-- Under an observation, a surviving product would force exactly
the centers to have nonzero scalar coefficient. -/
theorem witness_balanced (ha : Fintype.card K = p^a)
    (u : I → K →+ G) (c : I → I) (hc : ∀ i, c (c i) = c i)
    (e : I → Digits p a → Fin d)
    (L : G →+ H) (v : I → K →+ H) (l : I → K)
    (hv : ∀ i, v (c i) = v i) (hl : ∀ i, L.comp (u i) = (v i).comp (scale (l i)))
    (hh : ¬ ∀ i, l i ≠ 0 ↔ c i = i) :
    push O (axes d L) (witness p u c e) = 0 := by
  have htop {t : K} (ht : t ≠ 0) : χ t ^ (p^a-1) = 1 := by
    rw [← ha,← map_pow,FiniteField.pow_card_sub_one_eq_one _ ht,map_one]
  have hpos : 0 < p^a-1 := by rw [← ha]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  by_contra he
  rw [witness,map_prod] at he
  have active (i : I) (hi : c i = i) : l i ≠ 0 := by
    intro hz
    apply he
    refine prod_eq_zero (mem_univ i) ?_
    rw [centered,ite_eq_left hi,packet_project L _ _ _ _ (hl i),hz,
      WittVector.teichmuller_zero,zero_pow hpos.ne',zero_smul]
  apply hh
  intro i
  refine ⟨fun hn => ?_,active i⟩
  by_contra hi
  apply he
  refine prod_eq_zero (mem_univ i) ?_
  rw [centered,ite_eq_right hi,map_sub,packet_project L _ _ _ _ (hl i),
    packet_project L _ _ _ _ (hl (c i)),htop hn,htop (active _ (hc i)),hv,sub_self]

/-- Every slot occurs. Hence only the term keeping all slots in the
inclusion-exclusion formula for polarization can be nonzero. -/
theorem witness_polar (u : I → K →+ G) (c : I → I)
    (e : I → Digits p a → Fin d) (he : ∀ k, ∃ i j, e i j = k) :
    polar O d (witness p u c e) =
      ∏ i, centered c i (fun j => push O (u j) (digitProduct p a K)) := by
  rw [polar_apply,sum_eq_single ∅]
  · rw [card_empty,pow_zero,one_mul,witness,map_prod]
    refine prod_congr rfl fun i _ => ?_
    unfold centered
    split <;> simp only [map_sub,packet_total]
  · intro S _ hs
    obtain ⟨k,hk⟩ := ne_empty_iff_nonempty.mp hs
    obtain ⟨i,j,rfl⟩ := he k
    apply mul_eq_zero_of_right
    rw [witness,map_prod]
    refine prod_eq_zero (mem_univ i) ?_
    unfold centered
    split <;> simp only [map_sub,packet_drop _ _ S hk,sub_zero]
  · simp

/-- Multiplying out the subtractions leaves just the original full
product as every other term would contain a repeated center. -/
theorem centered_squares {R : Type*} [CommRing R]
    (x : I → R) (hx : ∀ i, x i * x i = 0) (c : I → I) (hc : ∀ i, c (c i) = c i) :
    (∏ i, centered c i x) = ∏ i, x i := by
  suffices h : ∀ S : Finset I, (∀ i ∈ S, c i ∈ S) →
      (∏ i ∈ S, centered c i x) = ∏ i ∈ S, x i from h univ (fun _ _ => mem_univ _)
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro hS
  by_cases hf : ∀ i ∈ S, c i = i
  · exact prod_congr rfl fun i hi => ite_eq_left (hf i hi)
  push Not at hf
  obtain ⟨i,hi,hne⟩ := hf
  have hmem (j : I) (hj : j ∈ S.erase i) : c j ∈ S.erase i := by
    apply mem_erase.mpr
    refine ⟨fun he => hne ?_,hS j (mem_erase.mp hj).2⟩
    rw [← he,hc]
  have hj := mem_erase.mpr ⟨hne,hS i hi⟩
  have hz : x (c i) * ∏ j ∈ S.erase i, x j = 0 := by
    rw [← mul_prod_erase _ x hj,← mul_assoc,hx,zero_mul]
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ x hi,
    ih _ (erase_ssubset hi) hmem,centered,ite_eq_right hne,sub_mul,hz,sub_zero]

end PhasePrices.Spike
