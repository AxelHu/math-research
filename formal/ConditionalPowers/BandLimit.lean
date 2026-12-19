import ConditionalPowers.Translation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import ConditionalPowers.BandLp
import MultiplicativeConvolutions.Density
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! The analytic last step of the dyadic band criterion. The decay of the
bands, gradient bound, and weak approximate-identity convergence are
inputs; the quantitative L^1 tail, stronger integrability, and
translation modulus for the actual density are conclusions. -/

noncomputable section
open Filter Topology MeasureTheory Set Real
open scoped NNReal ENNReal

namespace ConditionalPowers.BandLimit
open Translation BandLp

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

def bands (f : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ := f (n+1) x - f n x
def total (f : ℕ → X → ℝ) (x : X) : ℝ := f 0 x + ∑' n, bands f n x

def decay (c : ℝ) : ℝ≥0∞ := (2:ℝ≥0∞)^(-c)

lemma band_decay_power {c : ℝ} (n : ℕ) :
    ((2:ℝ≥0∞)^n)^(-c) = (decay c)^n := by
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,decay,←ENNReal.rpow_mul_natCast,mul_comm]

lemma decay_lt_one {c : ℝ} (hc : 0<c) : decay c<1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma decay_budget_ne_top {c : ℝ} (hc : 0<c) (A : ℝ≥0) :
    (A:ℝ≥0∞) * (1-decay c)⁻¹ ≠ ∞ := by
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (decay_lt_one hc)).ne')

lemma eventual_abs {f : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) ν)
    {c : ℝ} (hc : 0<c) (A : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖bands f n x‖ₑ ∂ν) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)) :
    ∀ᵐ x ∂ν, Summable (fun n => ‖bands f n x‖) := by
  have hm (n : ℕ) : AEMeasurable (fun x => ‖bands f n x‖ₑ) ν :=
    ((hf (n+1)).sub (hf n)).aestronglyMeasurable.enorm
  have Hi : (∫⁻ x, ∑' n, ‖bands f n x‖ₑ ∂ν) < ∞ := by
    rw [lintegral_tsum hm]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum h₁) ?_
    simp_rw [band_decay_power]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    exact (decay_budget_ne_top hc A).lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) Hi.ne] with x h
  simpa only [enorm_eq_nnnorm,coe_nnnorm,ENNReal.tsum_coe_ne_top_iff_summable_coe] using h.ne

lemma l1_integrable_and_stronger {f : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) ν)
    {c k : ℝ} (hc : 0<c) (hk : 0≤k) (A B B₀ : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖bands f n x‖ₑ ∂ν) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c))
    (hSup : ∀ n, ∀ᵐ x ∂ν, ‖bands f n x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^n)^k)
    (hbase : ∀ᵐ x ∂ν, ‖f 0 x‖ₑ ≤ (B₀:ℝ≥0∞)) :
    Integrable (total f) ν ∧ ∃ ε : ℝ, 0<ε ∧ MemLp (total f) (ENNReal.ofReal (1+ε)) ν := by
  have hm (n : ℕ) : AEStronglyMeasurable (bands f n) ν :=
    ((hf (n+1)).sub (hf n)).aestronglyMeasurable
  have h1sum := actual_sum_memLp hm hc (le_refl (1:ℝ)) (by simpa using hc) A B h₁ hSup
  have hg : Integrable (total f) ν := by
    norm_num only [ENNReal.ofReal_one] at h1sum
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hf 0)).add h1sum)
  obtain ⟨ε,he,hε⟩ := actual_sum_some_lp hm hc hk A B h₁ hSup
  have base : MemLp (f 0) (ENNReal.ofReal (1+ε)) ν := by
    have HI := interpolation (hf 0).aestronglyMeasurable (show 1≤1+ε by linarith)
      (show (∫⁻ x, ‖f 0 x‖ₑ ∂ν) ≤ ∫⁻ x, ‖f 0 x‖ₑ ∂ν from le_rfl) hbase
    refine ⟨(hf 0).aestronglyMeasurable,HI.trans_lt ?_⟩
    rw [←ofReal_integral_norm_eq_lintegral_enorm (hf 0)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top)
  exact ⟨hg,ε,he,base.add hε⟩

/-- The actual pointwise sum has the exact geometrically decaying L^1
tail needed by the translation and weak-density arguments. -/
theorem geometric_tail {f : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) ν)
    (hg : Integrable (total f) ν) {c : ℝ} (hc : 0<c) (A : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖bands f n x‖ₑ ∂ν) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)) :
    ∀ n, (∫ x, ‖total f x-f n x‖ ∂ν) ≤
       (((A:ℝ≥0∞)*(1-decay c)⁻¹).toReal) * ((2:ℝ)^n)^(-c) := by
  intro n
  have h (j : ℕ) : AEMeasurable (fun x => ‖bands f (j+n) x‖ₑ) ν :=
    ((hf (j+n+1)).sub (hf (j+n))).aestronglyMeasurable.enorm
  have budget : (∫⁻ x, ‖total f x-f n x‖ₑ ∂ν) ≤
    (A:ℝ≥0∞)*(1-decay c)⁻¹*(decay c)^n := by
    calc
      _ ≤ ∫⁻ x, ∑' j, ‖bands f (j+n) x‖ₑ ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [eventual_abs hf hc A h₁] with x hx
        have hsum : (∑ j ∈ Finset.range n, bands f j x) = f n x-f 0 x := by
          simpa only [bands] using Finset.sum_range_sub (fun j => f j x) n
        have H := hx.of_norm.sum_add_tsum_nat_add n
        rw [hsum] at H
        have e : total f x-f n x = ∑' j, bands f (j+n) x := by unfold total; linarith only [H]
        rw [e]
        exact enorm_tsum_le_tsum_enorm
      _ ≤ _ := by
        rw [lintegral_tsum h]
        refine (ENNReal.tsum_le_tsum fun j => h₁ (j+n)).trans_eq ?_
        simp_rw [band_decay_power,pow_add,←mul_assoc]
        -- Factor out the starting index, then sum the common ratio.
        have e (j : ℕ) : (A:ℝ≥0∞)*(decay c)^j*(decay c)^n =
            ((A:ℝ≥0∞)*(decay c)^n)*(decay c)^j := by ac_rfl
        simp_rw [e,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
        ac_rfl
  have bfin : (A:ℝ≥0∞)*(1-decay c)⁻¹*(decay c)^n ≠ ∞ := by
    have H := decay_budget_ne_top hc A
    have H' : decay c ≠ ∞ := (decay_lt_one hc).trans ENNReal.one_lt_top |>.ne
    exact ENNReal.mul_ne_top H (ENNReal.pow_ne_top H')
  have e := integral_norm_eq_lintegral_enorm ((hg.sub (hf n)).aestronglyMeasurable)
  simp only [Pi.sub_apply] at e
  rw [e]
  refine (ENNReal.toReal_mono bfin budget).trans_eq (?_)
  rw [ENNReal.toReal_mul,←band_decay_power,←ENNReal.toReal_rpow,ENNReal.toReal_pow]
  norm_num


private lemma real_decay {c : ℝ} (n : ℕ) :
    ((2:ℝ)^n)^(-c) = ((2:ℝ)^(-c))^n := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]

private theorem test_l1_limit {f : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) ν)
    {g : X → ℝ} (hg : Integrable g ν) {a : ℝ} (ha : 0<a) (K : ℝ)
    (hK : ∀ n, ∫ x, ‖g x-f n x‖ ∂ν ≤ K*((2:ℝ)^n)^(-a))
    {u : X → ℝ} (hu : AEStronglyMeasurable u ν) {R : ℝ} (hR : 0≤R) (huR : ∀ x, ‖u x‖≤R) :
    Tendsto (fun n => ∫ x, u x*f n x ∂ν) atTop (𝓝 (∫ x, u x*g x ∂ν)) := by
  have bound n : dist (∫ x, u x*f n x ∂ν) (∫ x, u x*g x ∂ν) ≤ R*K*((2:ℝ)^n)^(-a) := by
    have hin := (hf n).bdd_mul hu (Eventually.of_forall huR)
    have hig := hg.bdd_mul hu (Eventually.of_forall huR)
    rw [dist_comm,dist_eq_norm,←integral_sub hig hin]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, R*‖g x-f n x‖ ∂ν := by
        apply integral_mono (hig.sub hin).norm (((hg.sub (hf n)).norm).const_mul _)
        intro x
        change ‖u x*g x-u x*f n x‖≤R*‖g x-f n x‖
        rw [←mul_sub,norm_mul]
        exact mul_le_mul_of_nonneg_right (huR x) (norm_nonneg _)
      _ ≤ _ := by rw [integral_const_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (hK n) hR
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) bound ?_
  simp_rw [real_decay]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤(2:ℝ)^(-a))
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul (R*K)

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Signed smooth approximations with the stated Fourier-band estimates
have one and the same limiting density in L^1 and L^(1+ε), with a
power modulus for translations. This theorem does not assume positivity
of the approximants or of the bands. -/
theorem canonical_density_of_bands {ν μ : Measure E} [ν.IsAddRightInvariant] [SigmaFinite ν]
    [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : ℕ → E → ℝ) (hf : ∀ n, Integrable (f n) ν)
    {c k D : ℝ} (hc : 0<c) (hk : 0≤k) (hD : 0≤D) (A B B₀ : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖bands f n x‖ₑ ∂ν)≤(A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c))
    (hSup : ∀ n, ∀ᵐ x ∂ν, ‖bands f n x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^n)^k)
    (hbase : ∀ᵐ x ∂ν, ‖f 0 x‖ₑ≤(B₀:ℝ≥0∞))
    (grad : ∀ n h, translationError ν (f n) h≤D*(2:ℝ)^n*‖h‖)
    (weak : ∀ u : E → ℝ, Continuous u → ∀ R : ℝ, 0≤R → (∀ x, ‖u x‖≤R) →
      Tendsto (fun n => ∫ x, u x*f n x ∂ν) atTop (𝓝 (∫ x, u x ∂μ))) :
    (total f =ᵐ[ν] fun x => (μ.rnDeriv ν x).toReal) ∧
    μ=ν.withDensity (fun x => ENNReal.ofReal (total f x)) ∧
      Integrable (total f) ν ∧ (∃ ε : ℝ, 0<ε ∧ MemLp (total f) (ENNReal.ofReal (1+ε)) ν) ∧
      (∃ C : ℝ, 0<C ∧ ∀ h, translationError ν (total f) h≤C*‖h‖^(min (c/2) (1/2))) := by
  let diff (n : ℕ) : ℝ := ∫ x, ‖bands f n x‖ ∂ν
  let bnd (n : ℕ) : ℝ := (A:ℝ)*((2:ℝ)^(-c))^n
  have db (n : ℕ) : diff n ≤ bnd n := by
    have e : Integrable (bands f n) ν := (hf (n+1)).sub (hf n)
    have fin : (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)≠∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.pow_pos (by norm_num) n).ne'
        (ENNReal.pow_ne_top (by norm_num)))
    have hb := ENNReal.toReal_mono fin (h₁ n)
    rw [←integral_norm_eq_lintegral_enorm e.aestronglyMeasurable,
      ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.toReal_pow,ENNReal.toReal_ofNat,real_decay] at hb
    simpa [diff,bnd] using hb
  have hbnd : Summable bnd :=
    (summable_geometric_of_lt_one (by positivity : (0:ℝ)≤2^(-c))
        (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
  have hsum : Summable diff :=
    Summable.of_nonneg_of_le (g:=diff) (fun n => integral_nonneg (fun x => norm_nonneg (bands f n x))) db hbnd
  have hac : μ ≪ ν := MultiplicativeConvolutions.ac_of_summable_bands f hf (show Summable diff from hsum) fun u hu hR =>
    weak u hu 1 zero_le_one hR
  obtain ⟨hg,hLp⟩ := l1_integrable_and_stronger hf hc hk A B B₀ h₁ hSup hbase
  let K : ℝ := (((A:ℝ≥0∞)*(1-decay c)⁻¹).toReal)
  have tail := geometric_tail hf hg hc A h₁
  have hR : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have eq : total f =ᵐ[ν] fun x => (μ.rnDeriv ν x).toReal := by
    apply ae_eq_of_integral_contDiff_smul_eq hg.locallyIntegrable hR.locallyIntegrable
    intro u hu hs
    obtain ⟨R,hR'⟩ := hs.exists_bound_of_continuous hu.continuous
    let R' := |R|
    have bound (x : E) : ‖u x‖≤R' := (hR' x).trans (le_abs_self _)
    have a := test_l1_limit hf hg hc K tail hu.continuous.aestronglyMeasurable (abs_nonneg _) bound
    have w := weak u hu.continuous R' (abs_nonneg _) bound
    have e := tendsto_nhds_unique a w
    rw [←integral_toReal_rnDeriv_mul hac (f:=u)] at e
    simpa only [smul_eq_mul,mul_comm] using e
  have measure_eq : μ = ν.withDensity (fun x => ENNReal.ofReal (total f x)) := by
    rw [←Measure.withDensity_rnDeriv_eq μ ν hac]
    apply withDensity_congr_ae
    filter_upwards [eq,Measure.rnDeriv_lt_top μ ν] with x hx hx'
    rw [hx,ENNReal.ofReal_toReal hx'.ne]
  exact ⟨eq,measure_eq,hg,hLp,
    translation_power ν hg f hf hc ENNReal.toReal_nonneg hD tail grad⟩

/-- Existential version of the canonical density theorem. -/
theorem regular_density_of_bands {ν μ : Measure E} [ν.IsAddRightInvariant] [SigmaFinite ν]
    [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : ℕ → E → ℝ) (hf : ∀ n, Integrable (f n) ν)
    {c k D : ℝ} (hc : 0<c) (hk : 0≤k) (hD : 0≤D) (A B B₀ : ℝ≥0)
    (h₁ : ∀ n, (∫⁻ x, ‖bands f n x‖ₑ ∂ν)≤(A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c))
    (hSup : ∀ n, ∀ᵐ x ∂ν, ‖bands f n x‖ₑ≤(B:ℝ≥0∞)*((2:ℝ≥0∞)^n)^k)
    (hbase : ∀ᵐ x ∂ν, ‖f 0 x‖ₑ≤(B₀:ℝ≥0∞))
    (grad : ∀ n h, translationError ν (f n) h≤D*(2:ℝ)^n*‖h‖)
    (weak : ∀ u : E → ℝ, Continuous u → ∀ R : ℝ, 0≤R → (∀ x, ‖u x‖≤R) →
      Tendsto (fun n => ∫ x, u x*f n x ∂ν) atTop (𝓝 (∫ x, u x ∂μ))) :
    ∃ g : E → ℝ, μ=ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      Integrable g ν ∧ (∃ ε : ℝ, 0<ε ∧ MemLp g (ENNReal.ofReal (1+ε)) ν) ∧
      (∃ C : ℝ, 0<C ∧ ∀ h, translationError ν g h≤C*‖h‖^(min (c/2) (1/2))) := by
  exact ⟨total f,(canonical_density_of_bands f hf hc hk hD A B B₀ h₁ hSup hbase grad weak).2⟩

end Density
end ConditionalPowers.BandLimit
