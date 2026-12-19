import ConditionalPowers.OriginalAhlforsSharp
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
namespace ConditionalPowers.OriginalSharpScaleBounds
open OriginalAhlforsSharp
/-- Convert fixed-ratio symbolic bounds with possibly different diameter and gap constants into true ball estimates. -/
theorem from_scales {X:Type*} [MetricSpace X] [MeasurableSpace X] (μ:Measure X) (K:Set X) {r g D s:ℝ}
    (hr:0<r) (h1:r<1) (hg:0<g) (hD:0<D) (hs:0≤s)
    (all:∀ x∈K,∀ n:ℕ,∀ b:ℝ,(D*r^n<b → (r^n)^s≤μ.real (ball x b)) ∧
      (b≤g*r^n → μ.real (ball x b)≤(r^n)^s)):Bounds μ K s:=by
  refine ⟨(r/D)^s,(g*r)^(-s),min D g,rpow_pos_of_pos (div_pos hr hD) _,rpow_pos_of_pos (mul_pos hg hr) _,lt_min hD hg,?_⟩
  intro x hx b hb small
  obtain ⟨n,nl,nu⟩:=exists_nat_pow_near_of_lt_one (div_pos hb hD) ((div_le_one hD).mpr (small.trans (min_le_left ..))) hr h1
  obtain ⟨m,ml,mu⟩:=exists_nat_pow_near_of_lt_one (div_pos hb hg) ((div_le_one hg).mpr (small.trans (min_le_right ..))) hr h1
  constructor
  · apply le_trans _ ((all x hx (n+1) b).1 (by nlinarith [(lt_div_iff₀ hD).mp nl]))
    rw [←Real.mul_rpow (div_pos hr hD).le hb.le,pow_succ']
    apply Real.rpow_le_rpow (mul_nonneg (div_pos hr hD).le hb.le) _ hs
    have e:=mul_le_mul_of_nonneg_left nu hr.le
    convert e using 1;ring
  · apply ((all x hx m b).2 (by nlinarith [(div_le_iff₀ hg).mp mu])).trans
    have op:r^m≤b/(g*r):=by
      apply (le_div_iff₀ (mul_pos hg hr)).mpr;rw [pow_succ] at ml;nlinarith [(lt_div_iff₀ hg).mp ml]
    have le:=Real.rpow_le_rpow (pow_nonneg hr.le _) op hs
    rwa [Real.div_rpow hb.le (mul_pos hg hr).le,div_eq_inv_mul,←Real.rpow_neg (mul_pos hg hr).le] at le
#print axioms from_scales
end ConditionalPowers.OriginalSharpScaleBounds
