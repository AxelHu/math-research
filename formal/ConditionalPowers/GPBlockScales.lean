import ConditionalPowers.GPWords
import ConditionalPowers.SharpScalePassage

/-! Logarithmic gaps and geometric losses for an arithmetic progression
of block lengths. -/

noncomputable section
namespace ConditionalPowers.GPBlockScales

open Filter Topology Real GPWords SharpScalePassage

def level (Q n L : ℕ) := Q + (L+1)*n
def radii (Q n L : ℕ) := (scale (level Q n L))⁻¹

theorem positive (Q L : ℕ) {n : ℕ} (hn : 0 < n) : 0 < level Q n L :=
  by unfold level; positivity

theorem large {n : ℕ} (hn : 0 < n) : 1 < scale n :=
  one_lt_pow₀ (by norm_num) hn.ne'

theorem mul (L n : ℕ) : scale (L*n) = (scale n)^L := by
  rw [Nat.mul_comm]
  exact pow_mul _ _ _

theorem regular (Q : ℕ) {n : ℕ} (hn : 0 < n) : Scales (radii Q n) := by
  have pos := scale_pos n
  have seq : Tendsto (radii Q n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun L =>
      show 0 < radii Q n L from inv_pos.mpr (scale_pos _)⟩
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr pos.le)
      (inv_lt_one_of_one_lt₀ (large hn))
    have h' := (h.comp (tendsto_add_atTop_nat 1)).mul_const ((scale Q)⁻¹)
    change Tendsto (fun L => radii Q n L) atTop (𝓝 0)
    simpa only [radii,level,scale_add,mul,mul_inv_rev,inv_pow,zero_mul,Function.comp_def] using h'
  have ln : Tendsto (fun L => log (radii Q n (L+1))) atTop atBot :=
    tendsto_log_nhdsGT_zero.comp (seq.comp (tendsto_add_atTop_nat 1))
  have next (L : ℕ) : log (radii Q n L) = log (radii Q n (L+1)) + log (scale n) := by
    have eq : level Q n (L+1) = level Q n L + n := by
      unfold level
      rw [Nat.add_mul (L+1) 1,one_mul,add_assoc]
    unfold radii
    rw [eq,scale_add,log_inv,log_inv,log_mul (scale_pos _).ne' pos.ne']
    ring
  refine ⟨seq,?_⟩
  have h : Tendsto (fun L => 1 + log (scale n) * (log (radii Q n (L+1)))⁻¹)
      atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_inv_atBot_zero.comp ln).const_mul (log (scale n))).const_add 1
  refine h.congr' (Eventually.of_forall fun L => ?_)
  have neg : log (radii Q n (L+1)) < 0 :=
    log_neg (inv_pos.mpr (scale_pos _))
      (inv_lt_one_of_one_lt₀ (large (positive Q (L+1) hn)))
  change _ = log (radii Q n L) / log (radii Q n (L+1))
  rw [next L,add_div,div_self neg.ne,div_eq_mul_inv]

theorem commute (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (s : ℝ) :
    (x^m)^s = (x^s)^m := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx,mul_comm,
    Real.rpow_mul hx,Real.rpow_natCast]

/-- At each accuracy choose the block long enough to absorb the
absolute constant in the direction average. -/
theorem choose_length {δ : ℝ} (hp : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ 40016 < (scale n)^δ := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow
    (show (1 : ℝ) < 125 by norm_num) hp)
  obtain ⟨n,hn,h0⟩ := ((h.eventually (eventually_gt_atTop 40016)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n,h0,?_⟩
  rw [scale,commute _ (by norm_num)]
  exact hn

theorem adjust (Q n L : ℕ) (δ : ℝ) :
    (40016 / scale n)^(L+1) * ((radii Q n L)^(1-δ))⁻¹ =
      (scale Q)^(1-δ) * (40016 / (scale n)^δ)^(L+1) := by
  have hn := scale_pos n
  have e : 40016 / (scale n)^δ = (40016 / scale n) * (scale n)^(1-δ) := by
    rw [Real.rpow_sub hn,Real.rpow_one]
    field_simp
  rw [e,radii,Real.inv_rpow (scale_pos _).le,inv_inv,level,scale_add,mul,
    Real.mul_rpow (scale_pos _).le (pow_nonneg hn.le _),commute _ hn.le,mul_pow]
  ring

end ConditionalPowers.GPBlockScales
