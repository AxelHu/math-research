import SharpChain.DiscreteLaw

/-! An explicit probability measure on the original finite carrier.
We retain the support, scale, and product event exactly. -/

noncomputable section
namespace SharpChain.Profile

open MeasureTheory Sample
open scoped Classical ENNReal

variable {α : Type*} [MeasurableSpace α] {S : Finset α} {w : α → ℝ}

def atomic (S : Finset α) (w : α → ℝ) : Measure α :=
  ∑ x ∈ S, ENNReal.ofReal (w x) • Measure.dirac x

theorem atomic_prob (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1) :
    IsProbabilityMeasure (atomic S w) := by
  constructor
  simp only [atomic,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw,hn,ENNReal.ofReal_one]

variable [MeasurableSingletonClass α]

theorem atomic_carried (S : Finset α) (w : α → ℝ) : Carried (atomic S w) S := by
  change atomic S w (S : Set α)ᶜ = 0
  rw [atomic,Measure.finset_sum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Measure.smul_apply,Measure.dirac_apply,
    Set.indicator_of_notMem (show x ∉ (S : Set α)ᶜ from not_not.mpr hx),smul_zero]

theorem atomic_atom (hw : ∀ x ∈ S, 0 ≤ w x) {x : α} (hx : x ∈ S) :
    atom (atomic S w) x = w x := by
  rw [atom, measureReal_def,atomic,Measure.finset_sum_apply,Finset.sum_eq_single_of_mem x hx]
  · rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_singleton x),smul_eq_mul,
      mul_one, ENNReal.toReal_ofReal (hw x hx)]
  intro y _ hy
  rw [Measure.smul_apply,Measure.dirac_apply,
    Set.indicator_of_notMem (show y ∉ ({x} : Set α) from hy),smul_zero]

theorem atomic_outside (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (K : Finset α) :
    (atomic S w).real (K : Set α)ᶜ = ∑ x ∈ S \ K, w x := by
  haveI := atomic_prob hw hn
  rw [(atomic_carried S w).outside]
  exact Finset.sum_congr rfl fun x hx => atomic_atom hw (Finset.mem_sdiff.mp hx).1

theorem atomic_pairs [PartialOrder α] (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1) :
    ((atomic S w).prod (atomic S w)).real (crossings α) = crossMass S S w := by
  haveI := atomic_prob hw hn
  rw [(atomic_carried S w).pairs]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [atomic_atom hw hx,atomic_atom hw (Finset.mem_filter.mp hy).1]

end SharpChain.Profile
