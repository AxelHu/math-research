import Mathlib.RingTheory.MvPowerSeries.Order

/-! Direct coefficient tests at a first nonzero total degree.
The variables, the coefficient ring and the number of slots are arbitrary. -/

noncomputable section

namespace GuardTaylor

open Finset MvPowerSeries

variable {σ ι K : Type*} [CommRing K] {s : ℕ}
  {f g : MvPowerSeries σ K}

/-- All terms of total degree strictly less than s vanish. -/
def Below (s : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ d, Finsupp.degree d < s → coeff d f = 0

theorem below_zero : Below s (0 : MvPowerSeries σ K) :=
  fun _ _ => map_zero _

theorem Below.add (hf : Below s f) (hg : Below s g) : Below s (f + g) := by
  intro d hd
  rw [map_add, hf _ hd, hg _ hd, add_zero]

theorem below_sum {I : Finset ι} {u : ι → MvPowerSeries σ K}
    (h : ∀ i ∈ I, Below s (u i)) : Below s (∑ i ∈ I, u i) := by
  intro d hd
  rw [map_sum]
  exact sum_eq_zero fun i hi => h i hi _ hd

theorem Below.mul_left (hg : Below s g) (f : MvPowerSeries σ K) :
    Below s (f * g) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine sum_eq_zero ?_
  intro p hp
  rw [← mem_antidiagonal.mp hp, map_add] at hd
  rw [hg _ (by omega), mul_zero]

theorem Below.mul_right (hf : Below s f) (g : MvPowerSeries σ K) :
    Below s (f * g) := by
  rw [mul_comm]
  exact hf.mul_left _

/-- At the critical degree, every positive-degree term of the left
factor multiplies a vanishing coefficient of the right factor. -/
theorem Below.leading (hg : Below s g) (f : MvPowerSeries σ K)
    {d : σ →₀ ℕ} (hd : Finsupp.degree d = s) :
    coeff d (f * g) = constantCoeff f * coeff d g := by
  classical
  rw [coeff_mul, sum_eq_single_of_mem (0, d) (by simp)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  intro p hp hpne
  have hpair := mem_antidiagonal.mp hp
  have hn : p.1 ≠ 0 := by
    intro h0
    have h2 : p.2 = d := by simpa [h0] using hpair
    exact hpne (Prod.ext h0 h2)
  have hdeg : Finsupp.degree p.1 ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp hn
  rw [← hpair, map_add] at hd
  rw [hg _ (by omega), mul_zero]

end GuardTaylor
