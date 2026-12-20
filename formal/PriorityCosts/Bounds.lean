import PriorityCosts.Radicals

/-!
Each endpoint follows from an integer square comparison. Root bounds
are reused for the mass defect, the transfer, and the tail probability.
-/
noncomputable section
namespace PriorityCosts
open Real

private theorem enclose (n a : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (h : (a/10^22)^2 ≤ n) (h' : n ≤ ((a+1)/10^22)^2) :
    a/10^22 ≤ √n ∧ √n ≤ (a+1)/10^22 :=
  ⟨(le_sqrt (by positivity) hn).mpr h, sqrt_le_iff.mpr ⟨by positivity,h'⟩⟩

theorem eight_bounds :
    -2818365278/10^12 < rho 8 3 ∧ rho 8 3 < -2818365277/10^12 := by
  have a := enclose 2 14142135623730950488016 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := enclose 3 17320508075688772935274 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := enclose 5 22360679774997896964091 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := enclose 6 24494897427831780981972 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := enclose 7 26457513110645905905016 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f := enclose 8 28284271247461900976033 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [eight_radical]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2,f.1,f.2]

theorem negative_mass : mass 3 (raw 8) < 0 := by
  change rho 8 3 < 0
  linarith only [eight_bounds.2]

set_option maxHeartbeats 800000 in
theorem nine_bounds :
    12261106005928/10^16 < m3 ∧ m3 < 12261106005929/10^16 ∧
    668229734063/10^16 < m6 ∧ m6 < 668229734064/10^16 ∧
    855776697816931/10^16 < gap ∧ gap < 855776697816932/10^16 := by
  have a := enclose 2 14142135623730950488016 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := enclose 3 17320508075688772935274 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := enclose 5 22360679774997896964091 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := enclose 6 24494897427831780981972 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := enclose 7 26457513110645905905016 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f := enclose 8 28284271247461900976033 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [delta_formula,raw_step]
  simp only [m3,m6,triple_radical,six_radical]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2,f.1,f.2]

theorem gap_pos : 0 < gap := by linarith only [nine_bounds.2.2.2.2.1]

theorem eta_bounds : 141819521/10^12 < eta ∧ eta < 141819522/10^12 := by
  obtain ⟨a,b,c,d,e,f⟩ := nine_bounds
  unfold eta
  constructor <;> linarith only [a,b,c,d,e,f]

theorem small_transfer : 0 < eta ∧ 2*eta < m3 := by
  constructor <;> linarith only [eta_bounds.1,eta_bounds.2,nine_bounds.1]

theorem forced_bounds :
    -1657202416/10^12 < -eta/gap ∧ -eta/gap < -1657202415/10^12 := by
  obtain ⟨a,b,c,d,e,f⟩ := nine_bounds
  rw [lt_div_iff₀ gap_pos,div_lt_iff₀ gap_pos]
  unfold eta
  constructor <;> linarith only [a,b,c,d,e,f]

end PriorityCosts
