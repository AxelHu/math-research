import CircleLists.Ordered.RankOneDual

/-! Integrating the scalar Young inequality against arbitrary rows and any square-integrable test function. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [Fintype Z] [MeasurableSpace W] {ν : Measure W}
variable {u : W → Z → ℂ} {b : W → ℂ}

def applyRows (ν : Measure W) (u : W → Z → ℂ) (b : W → ℂ) (z : Z) :=
  ∫ w, u w z * b w ∂ν

theorem applyRows_form (hu : ∀ z, MemLp (fun w => u w z) 2 ν) (hb : MemLp b 2 ν)
    (x : Z → ℂ) :
    star x ⬝ᵥ applyRows ν u b = ∫ w, (star x ⬝ᵥ u w) * b w ∂ν := by
  simp only [dotProduct,Finset.sum_mul,mul_assoc,applyRows]
  erw [integral_finset_sum univ (fun z _ => ((hu z).integrable_mul hb).const_mul (star (x z)))]
  apply sum_congr rfl
  intro z _
  exact (integral_const_mul (μ:=ν) (star (x z)) (fun w => u w z * b w)).symm

theorem integrated_young (hu : ∀ z, MemLp (fun w => u w z) 2 ν) (hb : MemLp b 2 ν)
    (x : Z → ℂ) (c : ℝ) :
    2*c*(star x ⬝ᵥ applyRows ν u b).re ≤
      (star x ⬝ᵥ (avg ν (fun w => square (u w)) *ᵥ x)).re +
        c^2*(∫ w, ‖b w‖^2 ∂ν) := by
  have ha : finiteEntries ν (fun w => square (u w)) :=
    fun z y => (hu z).integrable_mul (conj_lp (hu y))
  have hi := int_prod hu hb x
  have hj := int_form ha x
  have hk := int_norm_sq hb
  rw [applyRows_form hu hb,avg_form ha]
  have h := integral_mono (hi.re.const_mul (2*c)) (hj.re.add (hk.const_mul (c^2)))
    (fun w => rank_one_young x (u w) (b w) c)
  erw [integral_add hj.re (hk.const_mul (c^2)),integral_const_mul,integral_const_mul,
    integral_re hi,integral_re hj] at h
  exact h

end Average

end CircleLists.Ordered
