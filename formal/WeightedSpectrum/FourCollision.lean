import WeightedSpectrum.FourTight

/-! Multiplying two levels strictly reduces the product of the
partition sums at every positive tilt when there is a collision
between two distinct pairs of map labels. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical

namespace Dual

def density (p : Label → ℝ) (s x : ℝ) (g : Label) :=
  (p g)^((1/16)/(x+1/16)-1) * g.1^((s+x-1)/(x+1/16))

theorem as_density {p : Label → ℝ} {g : Label} (hp : 0 < p g) (hg : 0 < g.1)
    (s x : ℝ) : weight p s x g = p g * density p s x g := by
  rw [power_form hp hg, density, Real.rpow_sub_one hp.ne', ← mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem pair_density {p r : Label → ℝ} {z : Label × Label} (hp : 0 < p z.1)
    (hr : 0 < r z.2) (hg : 0 < z.1.1) (hh : 0 < z.2.1) (s x : ℝ) :
    weight p s x z.1 * weight r s x z.2 =
      p z.1 * r z.2 * ((p z.1 * r z.2)^((1/16)/(x+1/16)-1) *
        (combine z).1^((s+x-1)/(x+1/16))) := by
  rw [as_density hp hg,as_density hr hh,density,density,Real.mul_rpow hp.le hr.le,
    show (combine z).1 = z.1.1 * z.2.1 from rfl, Real.mul_rpow hg.le hh.le]
  ring

end Dual

namespace System
variable (S : System) (p : Law)

theorem testSum_density (n : ℕ) (s x : ℝ) :
    S.testSum p n s x = ∑ g ∈ S.products n,
      S.reference p n g * Dual.density (S.reference p n) s x g :=
  sum_congr rfl fun _ hg => Dual.as_density (S.reference_pos p hg) (S.output_pos hg) _ _

theorem pair_le {n m : ℕ} {z : Label × Label}
    (hz : z ∈ S.products n ×ˢ S.products m) :
    S.reference p n z.1 * S.reference p m z.2 ≤ S.reference p (n+m) (combine z) := by
  rw [S.reference_split p (S.combine_mem hz)]
  exact single_le_sum (f:=fun w : Label × Label => S.reference p n w.1 * S.reference p m w.2)
    (fun w _ => mul_nonneg (S.reference_nonneg _ _ _) (S.reference_nonneg _ _ _))
    (mem_filter.mpr ⟨hz,rfl⟩)

theorem pair_lt {n m : ℕ} {z w : Label × Label}
    (hz : z ∈ S.products n ×ˢ S.products m) (hw : w ∈ S.products n ×ˢ S.products m)
    (hne : z ≠ w) (he : combine z = combine w) :
    S.reference p n z.1 * S.reference p m z.2 < S.reference p (n+m) (combine z) := by
  let A := (S.products n ×ˢ S.products m).filter (fun y => combine y = combine z)
  let f := fun y : Label × Label => S.reference p n y.1 * S.reference p m y.2
  have hz' : z ∈ A := mem_filter.mpr ⟨hz,rfl⟩
  have hw' : w ∈ A.erase z := mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hw,he.symm⟩⟩
  have hpos : 0 < ∑ y ∈ A.erase z, f y := by
    refine sum_pos (fun y hy => ?_) ⟨w,hw'⟩
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_of_mem_erase hy)).1
    exact mul_pos (S.reference_pos p ha) (S.reference_pos p hb)
  rw [S.reference_split p (S.combine_mem hz)]
  change f z < ∑ y ∈ A, f y
  rw [← add_sum_erase A f hz']
  exact lt_add_of_pos_right _ hpos

theorem testSum_strict (s : ℝ) {x : ℝ} (hx : 0 < x) {n m : ℕ} {z w : Label × Label}
    (hz : z ∈ S.products n ×ˢ S.products m) (hw : w ∈ S.products n ×ˢ S.products m)
    (hne : z ≠ w) (he : combine z = combine w) :
    S.testSum p (n+m) s x < S.testSum p n s x * S.testSum p m s x := by
  have ha : (1/16:ℝ)/(x+1/16)-1 < 0 :=
    sub_neg.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [S.testSum_density p (n+m),S.integrate_pair]
  unfold testSum Dual.partition
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_lt_sum ?_ ⟨z,hz,?_⟩
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_product.mp hu
    have hpos := mul_pos (S.reference_pos p h1) (S.reference_pos p h2)
    rw [Dual.pair_density (z:=u) (S.reference_pos p h1) (S.reference_pos p h2)
      (S.output_pos h1) (S.output_pos h2), Dual.density]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hpos (S.pair_le p hu) ha.le)
      (Real.rpow_nonneg (S.output_pos (S.combine_mem hu)).le _)) hpos.le
  · obtain ⟨h1,h2⟩ := mem_product.mp hz
    have hpos := mul_pos (S.reference_pos p h1) (S.reference_pos p h2)
    rw [Dual.pair_density (z:=z) (S.reference_pos p h1) (S.reference_pos p h2)
      (S.output_pos h1) (S.output_pos h2), Dual.density]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_neg hpos (S.pair_lt p hz hw hne he) ha)
      (Real.rpow_pos_of_pos (S.output_pos (S.combine_mem hz)) _)) hpos

end System
end WeightedSpectrum.Four
