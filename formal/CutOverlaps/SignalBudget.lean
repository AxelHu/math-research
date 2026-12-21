import CutOverlaps.SignalReport

/-! First fix the number of observations and bands. Then the
small-ball exponent can be chosen arbitrarily small. The
individual information charges may decay arbitrarily slowly. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Signal
open Components Grid Phase

theorem band_depth {a : ℝ} (ha : 0 < a) (L : ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ s : ℝ, s ≤ 1 → s * tolerance (a*n) ^ k ≤ period (L*n) := by
  obtain ⟨k,high⟩ := exists_nat_gt (L/a)
  refine ⟨k,?_⟩
  intro n s le
  refine (mul_le_of_le_one_left (pow_nonneg (tolerance_pos _).le k) le).trans ?_
  rw [←Angles.tolerance_power,period,Nat.cast_mul,←mul_assoc]
  exact tolerance_anti (mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp high).le
    (Nat.cast_nonneg _))

theorem linear_budget {a b ε B : ℝ} {err : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (cost : 0 ≤ B)
    (small : Tendsto err atTop (𝓝 0)) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, tolerance (a*n) ≤ tolerance (δ*n)/2 ∧
      ∀ I : ℝ, I ≤ err n * n →
      k*(δ*n+2+((1+I)/(b*(δ*n)))*(n*B)) ≤ ε*n := by
  let δ := min (a/2) (ε/(k+1))
  have pos : 0 < δ := by unfold δ; positivity
  have left : δ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have right : k*δ < ε := by
    have bound := (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mp
      (show δ ≤ ε/(k+1) from min_le_right _ _)
    linarith only [pos,bound]
  let C := B/(b*δ)
  have shrink : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim := (((shrink.const_mul 2).const_add δ).add
    ((shrink.add small).const_mul C)).const_mul (k:ℝ)
  simp only [mul_zero,add_zero] at lim
  refine ⟨δ,pos,?_⟩
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds right),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(a-δ)))]
    with n gn cap size
  have live : (0:ℝ) < n := by exact_mod_cast gn
  constructor
  · have gap : δ*n+1 ≤ a*n := by
      linarith only [(div_le_iff₀ (sub_pos.mpr left)).mp size]
    have half : tolerance 1 = 1/2 := by simpa using tolerance_nat 1
    refine (tolerance_anti gap).trans_eq ?_
    rw [tolerance_add,half]
    ring
  intro I hi
  have bound := mul_le_mul_of_nonneg_right cap.le live.le
  refine le_trans (b := k*(δ*n+2+((1+err n*n)/(b*(δ*n)))*(n*B))) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add le_rfl hi) (by positivity)) (by positivity)))
      (Nat.cast_nonneg _)
  apply le_trans _ bound
  apply le_of_eq
  unfold C
  field_simp

end CutOverlaps.Signal
