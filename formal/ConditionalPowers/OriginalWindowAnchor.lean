import ConditionalPowers.WindowIteration
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalWindowAnchor
open WindowCell WindowLayer WindowIteration TubeGridLabels
/-- Full sets of the original parameter law have full mass on every
positive-weight layer piece; measurability of the set is not needed. -/
theorem carried {b L:ℕ} (μ:Measure (E b)) (a:ℕ→Layer b) (B A:Set (E b))
    (dec:μ=(∑ i∈Finset.range L,total (a i))+μ.restrict B) (hA:μ Aᶜ=0)
    (i:ℕ) (hi:i<L) (j:Key b) (hj:j∈(a i).keys) (hp:0<(a i).w j):
    ∀ᵐ x ∂(a i).law j,x∈A:=by
  classical
  have h₁:(a i).w j • (a i).law j≤total (a i):=Finset.single_le_sum (f:=fun j=>(a i).w j • (a i).law j) (fun _ _=>bot_le) hj
  have h₂:total (a i)≤∑ z∈Finset.range L,total (a z):=Finset.single_le_sum (f:=fun z=>total (a z)) (fun _ _=>bot_le) (Finset.mem_range.mpr hi)
  have h₃:(a i).w j • (a i).law j≤μ:=by
    calc
      _≤_:=h₁.trans h₂
      _≤(∑ z∈Finset.range L,total (a z))+μ.restrict B:=le_add_of_nonneg_right (show (0:Measure (E b))≤μ.restrict B from bot_le)
      _=μ:=dec.symm
  have hzero:(a i).w j*((a i).law j) Aᶜ=0:=le_antisymm ((h₃ Aᶜ).trans hA.le) (zero_le _)
  have hu:((a i).law j) Aᶜ=0:=(mul_eq_zero.mp hzero).resolve_left hp.ne'
  exact ae_iff.mpr hu
/-- Any nonzero normalized piece has an anchor in its actual parameter
cell and in every set of full original parameter measure. Zero pieces
are irrelevant to the band integral and require no fictitious center. -/
theorem anchor {b L d:ℕ} (μ:Measure (E b)) (a:ℕ→Layer b) (B A:Set (E b))
    (dec:μ=(∑ i∈Finset.range L,total (a i))+μ.restrict B) (hA:μ Aᶜ=0)
    (S α:ℝ) (i:ℕ) (hi:i<L) (valid':valid (a i) d (scale S i) α) (j:Key b) (hj:j∈(a i).keys)
    (hν:(a i).law j≠0):∃ x∈A,x∈cell (scale S i)⁻¹ j:=by
  classical
  have hu:((a i).law j) Aᶜ=0:=ae_iff.mp (carried μ a B A dec hA i hi j hj (valid' j hj).1)
  let ν:=(a i).law j
  have notZero:ν univ≠0:=by intro e;exact hν (Measure.measure_univ_eq_zero.mp e)
  have both:∀ᵐ x ∂ν,x∈A ∧ x∈cell (scale S i)⁻¹ j:=(ae_iff.mpr hu).and (ae_iff.mpr (valid' j hj).2.2.1)
  by_contra! no
  have ff:∀ᵐ x ∂ν,False:=both.mono fun x hx=>no x hx.1 hx.2
  exact notZero (by simpa only [ae_iff,not_false_eq_true,Set.setOf_true] using ff)
#print axioms carried
#print axioms anchor
end ConditionalPowers.OriginalWindowAnchor
