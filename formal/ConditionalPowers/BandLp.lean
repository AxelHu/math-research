import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic

/-! Quantitative L^p summability of signed bands from their L^1 decay and
L^∞ growth. In particular an L^1 band decomposition can be summed in
some strictly stronger L^p without positivity of the individual bands. -/

noncomputable section
open Filter Topology MeasureTheory Set Real
open scoped NNReal ENNReal

namespace ConditionalPowers.BandLp

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

lemma interpolation {f : X → ℝ} (hf : AEStronglyMeasurable f ν)
    {p : ℝ} (hp : 1≤p) {A B : ℝ≥0∞}
    (h₁ : (∫⁻ x, ‖f x‖ₑ ∂ν)≤A) (hSup : ∀ᵐ x ∂ν, ‖f x‖ₑ≤B) :
    eLpNorm f (ENNReal.ofReal p) ν ≤ (B^(p-1)*A)^(1/p) := by
  have ppos : 0<p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ppos.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    _ ≤ ∫⁻ x, B^(p-1)*‖f x‖ₑ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hSup] with x hx
      have he : (‖f x‖ₑ)^p=(‖f x‖ₑ)^(p-1)*‖f x‖ₑ := by
        conv_lhs => rw [show p=(p-1)+1 by ring]
        rw [ENNReal.rpow_add_of_nonneg (p-1) 1 (by linarith) zero_le_one,ENNReal.rpow_one]
      rw [he]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith)) _
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ hf.enorm]
      exact mul_le_mul_right h₁ _

private lemma band_norm {f : X → ℝ} (hf : AEStronglyMeasurable f ν)
    {p c k : ℝ} (hp : 1≤p) (m : ℕ) (A B : ℝ≥0)
    (h₁ : (∫⁻ x, ‖f x‖ₑ ∂ν)≤(A:ℝ≥0∞)*((2:ℝ≥0∞)^m)^(-c))
    (hSup : ∀ᵐ x ∂ν, ‖f x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^m)^k) :
    eLpNorm f (ENNReal.ofReal p) ν ≤
      ((B:ℝ≥0∞)^(p-1)*A)^(1/p) * ((2:ℝ≥0∞)^((k*(p-1)-c)/p))^m := by
  refine (interpolation hf hp h₁ hSup).trans_eq ?_
  let R : ℝ≥0∞ := (2:ℝ≥0∞)^m
  let a : ℝ := k*(p-1)-c
  have R0 : R ≠ 0 := (ENNReal.pow_pos (show (0:ℝ≥0∞)<2 by norm_num) m).ne'
  have Rf : R ≠ ∞ := ENNReal.pow_ne_top (show (2:ℝ≥0∞)≠∞ by norm_num)
  have hq : 0≤p-1 := by linarith
  have hp' : 0≤1/p := by positivity
  change (((B:ℝ≥0∞)*R^k)^(p-1)*((A:ℝ≥0∞)*R^(-c)))^(1/p) =
    ((B:ℝ≥0∞)^(p-1)*↑A)^(1/p) * ((2:ℝ≥0∞)^(a/p))^m
  have ex : (((B:ℝ≥0∞)*R^k)^(p-1)*((A:ℝ≥0∞)*R^(-c))) =
      (((B:ℝ≥0∞)^(p-1)*↑A)*R^a) := by
    rw [ENNReal.mul_rpow_of_nonneg (hz:=hq), ←ENNReal.rpow_mul]
    have ea : R^a = R^(k*(p-1))*R^(-c) :=
      ENNReal.rpow_add (k*(p-1)) (-c) R0 Rf
    rw [ea]
    ac_rfl
  rw [ex,ENNReal.mul_rpow_of_nonneg (hz:=hp')]
  have pow : (R^a)^(1/p) = ((2:ℝ≥0∞)^(a/p))^m := by
    rw [←ENNReal.rpow_mul,←div_eq_mul_one_div]
    change ((2:ℝ≥0∞)^m)^(a/p) = _
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,mul_comm (m:ℝ),ENNReal.rpow_mul_natCast]
  rw [pow]

/-- Geometric summability of the L^p norms, with the exact strict
inequality on p needed by this interpolation argument. -/
theorem lp_summable {b : ℕ → X → ℝ} (hb : ∀ n, AEStronglyMeasurable (b n) ν)
    {c k p : ℝ} (hp : 1≤p) (hdec : k*(p-1)<c) (A B : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖b n x‖ₑ ∂ν) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c))
    (hSup : ∀ n, ∀ᵐ x ∂ν, ‖b n x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^n)^k) :
    (∑' n, eLpNorm (b n) (ENNReal.ofReal p) ν) < ∞ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
    band_norm (hb n) hp n A B (h₁ n) (hSup n)) ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have H : (2:ℝ≥0∞)^((k*(p-1)-c)/p)<1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith) (by linarith))
  have H0 : 1-(2:ℝ≥0∞)^((k*(p-1)-c)/p) ≠ 0 := by
    exact (tsub_pos_of_lt H).ne'
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top) ENNReal.coe_ne_top))
    (ENNReal.inv_ne_top.mpr H0).lt_top

/-- Positive L^1 decay guarantees almost-everywhere absolute summability.
The stronger L^p estimates then pass to the actual pointwise sum. -/
theorem actual_sum_memLp {b : ℕ → X → ℝ} (hb : ∀ n, AEStronglyMeasurable (b n) ν)
    {c k p : ℝ} (hc : 0<c) (hp : 1≤p) (hdec : k*(p-1)<c) (A B : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖b n x‖ₑ ∂ν) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c))
    (hSup : ∀ n, ∀ᵐ x ∂ν, ‖b n x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^n)^k) :
    MemLp (fun x => ∑' n,b n x) (ENNReal.ofReal p) ν := by
  let P := ENNReal.ofReal p
  let F : X → ℝ := fun x => ∑' n, b n x
  change MemLp F P ν
  have P1 : 1≤P := by simpa [P] using ENNReal.ofReal_le_ofReal hp
  have M := lp_summable hb hp hdec A B h₁ hSup
  have hm (n : ℕ) : AEMeasurable (fun x => ‖b n x‖ₑ) ν := (hb n).enorm
  have l1 : (∫⁻ x, ∑' n, ‖b n x‖ₑ ∂ν) < ∞ := by
    rw [lintegral_tsum hm]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum h₁) ?_
    have hpw (n : ℕ) : ((2:ℝ≥0∞)^n)^(-c) = ((2:ℝ≥0∞)^(-c))^n := by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,mul_comm,ENNReal.rpow_mul_natCast]
    simp_rw [hpw]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    have H := ENNReal.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ≥0∞)<2 by norm_num) (neg_neg_of_pos hc)
    have H0 := (tsub_pos_of_lt H).ne'
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.inv_ne_top.mpr H0).lt_top
  have msum : AEMeasurable (fun x => ∑' n, ‖b n x‖ₑ) ν :=
    AEMeasurable.ennreal_tsum (fun n => (hb n).enorm)
  have pt : ∀ᵐ x ∂ν,
      Tendsto (fun m => ∑ n ∈ Finset.range m, b n x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_lt_top' msum l1.ne] with x H
    have H' : Summable (fun n => ‖b n x‖) := by
      simpa only [enorm_eq_nnnorm,coe_nnnorm,ENNReal.tsum_coe_ne_top_iff_summable_coe] using H.ne
    exact H'.of_norm.hasSum.tendsto_sum_nat
  let f (m : ℕ) (x : X) := ∑ n ∈ Finset.range m,b n x
  have hf (m : ℕ) : AEStronglyMeasurable (f m) ν :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => hb j
  have hbnd (m : ℕ) : eLpNorm (f m) P ν ≤ ∑' n, eLpNorm (b n) P ν := by
    calc
      eLpNorm (f m) P ν ≤ ∑ j ∈ Finset.range m,eLpNorm (b j) P ν := by
        have he := eLpNorm_sum_le (f:=b) (s:=Finset.range m) (fun j _ => hb j) P1
        have E : (∑ j ∈ Finset.range m, b j) = f m := by
          funext x
          simp [f,Finset.sum_apply]
        rwa [E] at he
      _ ≤ _ := ENNReal.sum_le_tsum _
  have hpF : ∀ᵐ x ∂ν, Tendsto (fun m => f m x) atTop (𝓝 (F x)) := pt
  have HN : eLpNorm F P ν ≤ ∑' n, eLpNorm (b n) P ν :=
    Lp.eLpNorm_le_of_ae_tendsto (f:=f) (g:=F) (Eventually.of_forall hbnd) hf hpF
  have hFm : AEStronglyMeasurable F ν := aestronglyMeasurable_of_tendsto_ae
    (f:=f) (g:=F) atTop hf hpF
  exact ⟨hFm,HN.trans_lt M⟩

/-- If the dimensional sup-norm growth rate is nonnegative, the
range of permissible exponents contains an explicit p>1. -/
theorem actual_sum_some_lp {b : ℕ → X → ℝ} (hb : ∀ n, AEStronglyMeasurable (b n) ν)
    {c k : ℝ} (hc : 0<c) (hk : 0≤k) (A B : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖b n x‖ₑ ∂ν) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c))
    (hSup : ∀ n, ∀ᵐ x ∂ν, ‖b n x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^n)^k) :
    ∃ ε : ℝ, 0<ε ∧ MemLp (fun x => ∑' n,b n x) (ENNReal.ofReal (1+ε)) ν := by
  let ε := c/(k+1)
  have hD : 0 < k+1 := by linarith
  have he : 0<ε := div_pos hc hD
  have E : (k+1)*ε=c := by dsimp [ε]; field_simp
  exact ⟨ε,he,actual_sum_memLp hb hc (by linarith) (by linarith [E]) A B h₁ hSup⟩

end ConditionalPowers.BandLp
