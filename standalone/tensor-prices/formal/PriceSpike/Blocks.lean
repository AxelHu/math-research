module

public import PriceSpike.Field
public import PriceDescent.Products
public import PriceDescent.Polarization
public import PriceWitt.Carry

/-! One full group of Frobenius digits on each scalar axis.
A packet in separate slots tests only whether the scalar is zero.
After multiplying the slots its reduction is a nonzero multiple of mass. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar PhasePrices.Witt AddMonoidAlgebra Finset
open scoped Classical

variable {p a d : ℕ} [hp : Fact p.Prime]
variable {K G H : Type*} [Field K] [Fintype K]
  [AddCommGroup G] [AddCommGroup H]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

abbrev Digits (p a : ℕ) := Fin a × Fin (p-1)

theorem digit_sum (p a : ℕ) [h : Fact p.Prime] :
    (∑ i : Digits p a, p ^ i.1.val) = p^a-1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => p^i),mul_comm]
  have ht := geom_sum_mul_add (p-1) a
  rw [Nat.sub_add_cancel (show 1 ≤ p from h.out.pos)] at ht
  exact Nat.eq_sub_of_add_eq ht

def digitProduct (p a : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] :
    Table (WittVector p K) K :=
  ∏ i : Digits p a, theta p K (p ^ i.1.val)

theorem digitProduct_top [CharP K p] (ha : Fintype.card K = p^a) :
    ∃ u : Oˣ, digitProduct p a K = (u : O) • theta p K (Fintype.card K-1) := by
  have hx := atoms_weight (K := K) (p := p) (fun i : Digits p a => i.1.val)
  rw [digit_sum,← ha] at hx
  obtain ⟨u,hu⟩ := monomial_unit (p := p) ha (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (Nat.sub_lt Fintype.card_pos (by decide))
  refine ⟨u,?_⟩
  rw [← hu]
  have hm := canonical_weight ha (Nat.sub_lt Fintype.card_pos (by decide) :
    Fintype.card K-1 < Fintype.card K)
  rw [show digitWeight p a (Fintype.card K-1) = Fintype.card (Digits p a) by
    rw [ha,top_digitWeight,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]] at hm
  exact hx.eq ha hm (fun _ => rfl)

theorem digitProduct_residue [CharP K p] (ha : Fintype.card K = p^a) :
    ∃ u : K, u ≠ 0 ∧ mapRingHom K ρ (digitProduct p a K) = u • mass K K := by
  obtain ⟨v,hv⟩ := digitProduct_top ha
  refine ⟨ρ v,(v.isUnit.map ρ).ne_zero,?_⟩
  have hc : (Fintype.card K : Table K K) = 0 := by
    let _ : CharP (Table K K) p := table_charP
    exact (CharP.cast_eq_zero_iff _ p _).mpr (by
      rw [ha]
      apply dvd_pow_self
      exact fun he => Fintype.one_lt_card.ne (by rw [ha,he,pow_zero]))
  rw [hv,theta_top,scalar_change,map_neg,weight,map_sub,map_natCast,hc,zero_sub,neg_neg]
  simp only [mass,pt,map_sum,mapRingHom_single,map_one]

def packet (p : ℕ) [Fact p.Prime] (u : K →+ G) (e : Digits p a → Fin d) :
    Table (WittVector p K) (Fin d → G) :=
  ∏ i, push (WittVector p K) (slot G (e i))
    (push (WittVector p K) u (Witt.theta p K (p ^ i.1.val)))

theorem packet_project (L : G →+ H) (u : K →+ G) (e : Digits p a → Fin d)
    (c : K) (v : K →+ H) (h : L.comp u = v.comp (scale c)) :
    push O (axes d L) (packet p u e) =
      (χ c)^(p^a-1) • packet p v e := by
  simp only [packet,map_prod,push_push,← AddMonoidHom.comp_assoc,axes_slot]
  simp only [AddMonoidHom.comp_assoc,h,← push_push,Witt.eigen (pow_pos hp.out.pos _),
    push_scale,prod_smul,prod_pow_eq_pow_sum,digit_sum]

theorem packet_drop (u : K →+ G) (e : Digits p a → Fin d)
    (S : Finset (Fin d)) {i : Digits p a} (hi : e i ∈ S) :
    push O (remain G S) (packet p u e) = 0 := by
  rw [packet,map_prod]
  apply prod_eq_zero (mem_univ i)
  rw [push_push,remain_slot,ite_eq_left hi]
  exact mem_aug.mp (push_aug u (Witt.theta_mem _ _ _))

theorem packet_total (u : K →+ G) (e : Digits p a → Fin d) :
    push O (remain G ∅) (packet p u e) = push O u (digitProduct p a K) := by
  simp only [packet,map_prod,push_push,← AddMonoidHom.comp_assoc,remain_slot,notMem_empty,ite_false,
    AddMonoidHom.id_comp,digitProduct]

end PhasePrices.Spike
