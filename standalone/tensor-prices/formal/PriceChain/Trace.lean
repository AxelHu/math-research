module
public import PriceChain.Defect
public import Mathlib.FieldTheory.Finite.Trace

@[expose] public section

/-!
# Extracting a bilinear form over the alphabet field

For a finite extension K/k the average over nonzero scalar pairs
recovers any K-bilinear form from its k-valued trace. All p-valued
work can thus be carried out before the matrix arguments. The two
normalizing factors cancel because |K*| is −1 in K.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable (k : Type*) {K : Type*} [Field k] [Fintype k] [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K]

lemma sum_units_card (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (Fintype.card Kˣ : K) = -1 := by
  rw [Fintype.card_units, Nat.cast_sub (le_of_lt Fintype.one_lt_card),
    Nat.cast_card_eq_zero,Nat.cast_one,zero_sub]

lemma trace_average (z : K) :
    ∑ a : Kˣ, (a : K)⁻¹ * algebraMap k K (Algebra.trace k K ((a : K) * z)) = -z := by
  have hf (i : ℕ) (hi : i < finrank k K) (h0 : i ≠ 0) :
      ∑ a : Kˣ, (a : K)⁻¹ * ((a : K) * z) ^ (Fintype.card k ^ i) = 0 := by
    let d := Fintype.card k ^ i
    have h1 : 1 < d := one_lt_pow₀ Fintype.one_lt_card h0
    have h2 : d < Fintype.card K := by
      rw [Module.card_eq_pow_finrank (K := k)]
      exact Nat.pow_lt_pow_right Fintype.one_lt_card hi
    have hh : ∑ a : Kˣ, (a : K)^(d-1) = 0 := by
      rw [FiniteField.sum_pow_units,ite_eq_right
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
    calc
      _ = ∑ a : Kˣ, (a : K)^(d-1) * z^d := by
        apply sum_congr rfl
        intro a _
        change (a : K)⁻¹ * ((a : K) * z)^d = _
        have he : (a : K)^d = (a : K) * (a : K)^(d-1) := by
          rw [← pow_succ',Nat.sub_add_cancel h1.le]
        rw [mul_pow,← mul_assoc,he,inv_mul_cancel_left₀ a.ne_zero]
      _ = 0 := by rw [← sum_mul,hh,zero_mul]
  simp only [FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_eq_fintype_card,mul_sum]
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr Module.finrank_pos)
    (fun i hi h0 => hf i (mem_range.mp hi) h0)]
  simp only [pow_zero,pow_one, inv_mul_cancel_left₀ (Units.ne_zero _),
    sum_const,card_univ,nsmul_eq_mul,sum_units_card,neg_one_mul]

variable {k} {X : Type*} [AddCommGroup X] [Module K X]

abbrev Bi (k X : Type*) [Field k] [AddCommGroup X] := X →+ X →+ k

def average (f : X → K) (x : X) : K :=
  ∑ t : Kˣ, (t : K)⁻¹ * f ((t : K) • x)

lemma average_smul (f : X → K) (h0 : f 0 = 0) (c : K) (x : X) :
    average f (c • x) = c * average f x := by
  by_cases hc : c = 0
  · simp [hc,average,h0]
  let d := Units.mk0 c hc
  unfold average
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight d) (fun t : Kˣ => (t : K)⁻¹ * f ((t : K) • x))]
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  change (t : K)⁻¹ * f ((t : K) • (c • x)) = c * (((t : K) * c)⁻¹ * f (((t : K) * c) • x))
  rw [mul_smul,mul_inv_rev,← mul_assoc,← mul_assoc, mul_inv_cancel₀ hc, one_mul]

def component (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra k K] [Module K X]
    (c : Bi k X) : Form K X :=
  LinearMap.mk₂ K (fun x y =>
    average (fun u => average (fun v => algebraMap k K (c u v)) y) x)
    (fun x y z => by simp only [average,smul_add,map_add,AddMonoidHom.add_apply,
      mul_add,sum_add_distrib])
    (fun a x y => average_smul _ (by simp [average]) a x)
    (fun x y z => by simp only [average,smul_add,map_add,mul_add,sum_add_distrib])
    (fun a x y => by
      change ∑ t : Kˣ, (t : K)⁻¹ *
        average (fun v => algebraMap k K (c ((t : K) • x) v)) (a • y) =
        a * ∑ t : Kˣ, (t : K)⁻¹ * average (fun v => algebraMap k K (c ((t : K) • x) v)) y
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [average_smul _ (by simp),mul_left_comm])

omit [Fintype k] in
lemma component_apply (c : Bi k X) (x y : X) :
    component K c x y =
      ∑ a : Kˣ, (a : K)⁻¹ * ∑ b : Kˣ, (b : K)⁻¹ *
        algebraMap k K (c ((a : K) • x) ((b : K) • y)) := rfl

def traced (k : Type*) [Field k] [Algebra k K] (C : Form K X) : Bi k X :=
  AddMonoidHom.mk' (fun x => (Algebra.trace k K).toAddMonoidHom.comp (C x).toAddMonoidHom)
    (fun x y => AddMonoidHom.ext fun z => by simp)

theorem recover_trace (k : Type*) [Field k] [Fintype k] [Algebra k K] (C : Form K X) :
    component K (traced k C) = C := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [component_apply]
  have he (a b : Kˣ) :
      traced k C ((a : K) • x) ((b : K) • y) =
        Algebra.trace k K ((b : K) * ((a : K) * C x y)) := by
    change Algebra.trace k K (C ((a : K) • x) ((b : K) • y)) = _
    rw [LinearMap.BilinForm.smul_right,LinearMap.BilinForm.smul_left]
  simp only [he,trace_average, mul_neg, inv_mul_cancel_left₀ (Units.ne_zero _),
    sum_const,card_univ,nsmul_eq_mul,sum_units_card,neg_one_mul,neg_neg]

end
end PhasePrices.Chain
