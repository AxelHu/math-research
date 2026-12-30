module

public import PricePolar.Teich

/-! A cyclic augmentation generator and its action on the augmentation ideal. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]


open Finset

theorem pt_nat {R : Type*} [CommRing R] (n : ℕ) :
    (pt R (1 : ZMod p)) ^ n = pt R (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,pt_sum]

abbrev Cyclic (p : ℕ) [Fact p.Prime] := Table ℤ_[p] (ZMod p)

def quotientFactor (p : ℕ) [Fact p.Prime] : Cyclic p :=
  ∑ t : ZMod p, algebraMap ℤ_[p] (Cyclic p) (tau p t⁻¹) *
                    ∑ k ∈ Finset.range t.val, (pt ℤ_[p] (1 : ZMod p))^k

theorem theta_factor :
    theta p = quotientFactor p * step ℤ_[p] (1 : ZMod p) := by
  rw [theta, quotientFactor, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro t _
  rw [mul_assoc,step,step,geom_sum_mul,pt_nat,ZMod.natCast_zmod_val,Algebra.smul_def]

theorem residue_char (I : Ideal (Cyclic p)) [I.IsMaximal] :
    CharP (Cyclic p ⧸ I) p := by
  have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
    (algebraMap ℤ_[p] (Cyclic p)) (algebraMap_isIntegral_iff.mpr inferInstance) I
  have hmem : (p : ℤ_[p]) ∈ I.comap (algebraMap ℤ_[p] (Cyclic p)) := by
    rw [IsLocalRing.eq_maximalIdeal hm, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    simp
  have he : (p : Cyclic p ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    simpa only [Ideal.mem_comap,map_natCast] using hmem
  rcases (Nat.dvd_prime hp.out).mp (ringChar.dvd he) with h|h
  · have h1 := (ringChar.spec (Cyclic p ⧸ I) 1).mpr (by rw [h])
    simp at h1
  · have hc := ringChar.charP (Cyclic p ⧸ I)
    rw [h] at hc
    exact hc

theorem quotientFactor_unit : IsUnit (quotientFactor p) := by
  by_contra h
  obtain ⟨I,hm,hI⟩ := Ideal.exists_le_maximal (Ideal.span {quotientFactor p})
    (mt Ideal.span_singleton_eq_top.mp h)
  have : I.IsMaximal := hm
  have := residue_char I
  let π := Ideal.Quotient.mk I
  have h1 : π (pt ℤ_[p] (1 : ZMod p)) = 1 := by
    have he : (π (pt ℤ_[p] (1 : ZMod p)) - 1)^p = 0 := by
      rw [sub_pow_char,← map_pow,pt_nat,ZMod.natCast_self,pt_zero,map_one,one_pow,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
  have hv : π (quotientFactor p) = π (algebraMap ℤ_[p] (Cyclic p) (factor p)) := by
    simp only [quotientFactor,factor,map_sum,map_mul,map_pow,h1,
      one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,map_natCast]
  have hzero : π (quotientFactor p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI (Ideal.subset_span (Set.mem_singleton _)))
  exact ((factor_unit.map (algebraMap ℤ_[p] (Cyclic p))).map π).ne_zero (hv.symm.trans hzero)

end PhasePrices.Polar
