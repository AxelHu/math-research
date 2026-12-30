module

public import PricePolar.Product
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Ideal.GoingUp

/-! The eigenvector for nonzero scalar substitutions over the p-adic integers. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]


open Finset

def tau (p : ℕ) [Fact p.Prime] : ZMod p →* ℤ_[p] :=
  (WittVector.equiv p).toMonoidHom.comp (WittVector.teichmuller p)

@[simp] theorem tau_zero : tau p 0 = 0 := by
  change WittVector.equiv p (WittVector.teichmuller p (0 : ZMod p)) = 0
  rw [WittVector.teichmuller_zero,map_zero]

def reduce (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ZMod p :=
  WittVector.constantCoeff.comp (WittVector.equiv p).symm.toRingHom

@[simp] theorem tau_reduce (t : ZMod p) : reduce p (tau p t) = t := by
  change WittVector.constantCoeff ((WittVector.equiv p).symm
    (WittVector.equiv p (WittVector.teichmuller p t))) = t
  rw [RingEquiv.symm_apply_apply,WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]

def factor (p : ℕ) [Fact p.Prime] : ℤ_[p] :=
  ∑ t : ZMod p, tau p t⁻¹ * t.val

theorem factor_unit : IsUnit (factor p) := by
  have h : reduce p (factor p) = -1 := by
    simp only [factor,map_sum,map_mul,tau_reduce,map_natCast,ZMod.natCast_zmod_val]
    have hi : ∀ t : ZMod p, t⁻¹ * t = 1 - if t = 0 then 1 else 0 := by
      intro t
      by_cases ht : t = 0 <;> simp [ht]
    simp only [hi,sum_sub_distrib]
    simp [ZMod.card]
  apply IsLocalRing.notMem_maximalIdeal.mp
  have hs : Function.Surjective (reduce p) := fun t => ⟨_,tau_reduce t⟩
  rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs),
    RingHom.mem_ker,h]
  exact neg_ne_zero.mpr one_ne_zero

def theta (p : ℕ) [Fact p.Prime] : Table ℤ_[p] (ZMod p) :=
  ∑ t : ZMod p, tau p t⁻¹ • step ℤ_[p] t

theorem theta_mem : theta p ∈ aug ℤ_[p] (ZMod p) := by
  rw [mem_aug,theta,map_sum]
  apply sum_eq_zero
  intro t _
  rw [push_scale,mem_aug.mp (step_mem t),smul_zero]

def ray [Module (ZMod p) G] (v : G) : ZMod p →+ G :=
  AddMonoidHom.mk' (fun a => a • v) fun _ _ => add_smul _ _ _

@[simp] theorem ray_apply [Module (ZMod p) G] (v : G) (t : ZMod p) :
    ray (p := p) v t = t • v := rfl

theorem eigen (a : ZMod p) :
    push ℤ_[p] (ray (p := p) a) (theta p) = tau p a • theta p := by
  by_cases ha : a = 0
  · have h0 : ray (p := p) (0 : ZMod p) = 0 := by ext; simp
    rw [ha,h0,mem_aug.mp theta_mem,tau_zero,zero_smul]
  rw [theta,map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight₀ a ha) _ _ ?_
  intro x
  simp only [push_scale,push_step,ray_apply,smul_eq_mul,Equiv.mulRight₀_apply,
    smul_smul,← map_mul]
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ ha,one_mul]

end PhasePrices.Polar
