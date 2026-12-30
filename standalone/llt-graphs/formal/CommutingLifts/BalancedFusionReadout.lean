module
public import CommutingLifts.BalancedFusionSigned
public import CommutingLifts.CumulantsActual

/-!
# Evaluating the actual spline after the second alternation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace BalancedFusion

open Finset Module Cumulants
open scoped Classical

open ColorTable Equiv
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
  [LinearOrder L] {g : Grid V C T} {p : Pairs T} {S : Finset V}
open MvPolynomial
variable [Fintype V] [Fintype C] [Fintype T] [Fintype L]
  {A : Stock V L} {K : Type*} [Field K]
  {w v : A.Word}

def renamings (S : Finset V) := univ.filter (Fresh S)
def stabilizers (g : Grid V C T) (S : Finset V) :=
  (renamings S).filter (fun ρ => ρ⁻¹ ∈ g.group)

omit [Fintype C] [Fintype T] in
theorem stabilizers_pos (g : Grid V C T) (S : Finset V) : 0 < #(stabilizers g S) := by
  apply Finset.card_pos.mpr
  exact ⟨1,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩,by
    rw [inv_one]
    exact g.identity⟩⟩

/-- For a fixed row word the new letters are exactly those in S. -/
def readout (A : Stock V L) (K : Type*) [Field K] (S : Finset V) (w : A.Word) :
    (A.Word → K) →ₗ[K] K where
  toFun a := ∑ ρ ∈ renamings S, (((Perm.sign ρ : ℤ) : K)) * a (A.act w ρ)
  map_add' a b := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,
    mul_left_comm c]

def vector (g : Grid V C T) (A : Stock V L) (z : T → K) (w : A.Word) : A.Word → K :=
  fun y => eval z (g.project A (g.basisLift A K ⊤ w).val y)

namespace Strip
variable (h : Strip g p S) (hw : Largest S (A.read w)) (hv : g.Valid (A.read w))
  (z : T → K)
include h hw hv

omit [Fintype T] in
theorem vanishes (he : w < v) :
    readout A K S w (vector g A z v) = 0 := by
  change (∑ ρ ∈ renamings S, (((Perm.sign ρ : ℤ) : K)) * _) = 0
  apply sum_eq_zero
  intro ρ hr
  rw [vector,h.early hw hv (mem_filter.mp hr).2
    (g.basisSpec (K := K) A ⊤ v).early (.inl he),map_zero,mul_zero]

theorem value :
    readout A K S w (vector g A z w) =
      (#(stabilizers g S) : K) * eval z (Grid.blocks K ⊤ (g.inv (A.read w))) := by
  have one (ρ : Perm V) (hr : ρ ∈ renamings S) :
      (((Perm.sign ρ : ℤ) : K)) * vector g A z w (A.act w ρ) =
      if ρ⁻¹ ∈ g.group then eval z (Grid.blocks K ⊤ (g.inv (A.read w))) else 0 := by
    have t := congrArg (eval z) (h.diagonal hw hv (mem_filter.mp hr).2
      (g.basisSpec (K := K) A ⊤ w))
    simpa only [vector,map_mul,eval_C,apply_ite (eval z),map_zero] using t
  change (∑ ρ ∈ renamings S,
    (((Perm.sign ρ : ℤ) : K)) * vector g A z w (A.act w ρ)) = _
  rw [sum_congr rfl one,← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem nonzero [CharZero K] (hz : Function.Injective z) :
    readout A K S w (vector g A z w) ≠ 0 := by
  rw [h.value hw hv]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (stabilizers_pos g S).ne') ?_
  rw [Grid.blocks,map_prod]
  apply prod_ne_zero_iff.mpr
  intro t _
  rw [map_pow,Grid.factor,map_sub,eval_X,eval_X]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hz.ne t.property.ne))

end Strip

end BalancedFusion

end
end CommutingLifts
