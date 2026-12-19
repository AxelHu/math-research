import ConditionalPowers.SchwartzBounds
import ConditionalPowers.SchwartzWeak
import ConditionalPowers.BandLimit
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.PhysicalBandDensity
open SchwartzLowPass BandDeletion
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

def delta (φ : V→ℝ) (a : ℝ) (x : V) : ℂ := ((kernel φ (2*a) x - kernel φ a x : ℝ) : ℂ)

theorem delta_eq (φ : SchwartzMap V ℝ) (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0<a) :
    bandNorm (delta φ a) μ =
      ∫⁻ x, ‖smooth φ (2*a) μ x-smooth φ a μ x‖ₑ := by
  apply lintegral_congr
  intro x
  change ‖∫ y, ((kernel φ (2*a) (x-y)-kernel φ a (x-y):ℝ):ℂ) ∂μ‖ₑ = _
  rw [integral_complex_ofReal,integral_sub (SchwartzBounds.kernel_int φ μ (by positivity) x)
    (SchwartzBounds.kernel_int φ μ ha x)]
  simp only [← ofReal_norm_eq_enorm, Complex.norm_real, smooth]

def Regular (μ : Measure V) : Prop :=
  ∃ g : V→ℝ, μ=volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
    Integrable g volume ∧ (∃ ε : ℝ, 0<ε ∧ MemLp g (ENNReal.ofReal (1+ε)) volume) ∧
    ∃ C β : ℝ, 0<C ∧ 0<β ∧ ∀ h, (∫ x, ‖g (x+h)-g x‖) ≤ C*‖h‖^β

/-- One physical dyadic L¹ bound on this finite law supplies its actual density,
Lp improvement and L¹ translation modulus; the weak limit, size estimates and
smooth translation bounds are proved rather than assumed. -/
theorem data_of_gain (φ : SchwartzMap V ℝ) (hone : ∫ x, φ x = 1) (μ : Measure V)
    [IsFiniteMeasure μ] [μ.WeaklyRegular] (c : ℝ) (hc : 0<c) (A : ℝ≥0)
    (hg : ∀ n : ℕ, bandNorm (delta φ ((2:ℝ)^n)) μ ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)) :
    Regular μ ∧ μ = volume.withDensity (fun x => ENNReal.ofReal ((μ.rnDeriv volume x).toReal)) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => smooth φ ((2:ℝ)^n) μ x) atTop (𝓝 ((μ.rnDeriv volume x).toReal)) := by
  let f := fun n : ℕ => smooth φ ((2:ℝ)^n) μ
  let k := Module.finrank ℝ V
  let b0 : ℝ≥0 := ⟨μ.real univ * SchwartzMap.seminorm ℝ 0 0 φ, mul_nonneg measureReal_nonneg (apply_nonneg _ _)⟩
  let b1 : ℝ≥0 := b0*((2:ℝ≥0)^k+1)
  let D₀ := ∫⁻ x, ‖fderiv ℝ φ x‖ₑ
  let D := D₀.toReal * μ.real univ
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  have h₁ (n : ℕ) : (∫⁻ x, ‖f (n+1) x-f n x‖ₑ) ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c) := by
    simpa only [delta_eq φ μ (by positivity : 0<(2:ℝ)^n),f,pow_succ',Nat.succ_eq_add_one] using hg n
  have hf (n : ℕ) := SchwartzBounds.smooth_integrable φ μ (by positivity : 0<(2:ℝ)^n)
  have hsup (n : ℕ) (x : V) : ‖f n x‖ ≤ (b0:ℝ)*((2:ℝ)^n)^k :=
    SchwartzBounds.sup φ μ (by positivity) x
  have hbig (n : ℕ) : ∀ᵐ x ∂volume, ‖f (n+1) x-f n x‖ₑ ≤ (b1:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(k:ℝ) := by
    apply Eventually.of_forall
    intro x
    have hh : ‖f (n+1) x-f n x‖ ≤ (b1:ℝ)*((2:ℝ)^n)^k := by
      refine (norm_sub_le _ _).trans ((add_le_add (hsup (n+1) x) (hsup n x)).trans_eq ?_)
      dsimp only [b1]; push_cast; rw [pow_succ, mul_pow]; ring
    have hNN : ‖f (n+1) x-f n x‖₊ ≤ b1*((2:ℝ≥0)^n)^k := by exact_mod_cast hh
    rw [ENNReal.rpow_natCast]
    exact_mod_cast hNN
  have hbase : ∀ᵐ x ∂volume, ‖f 0 x‖ₑ ≤ (b0:ℝ≥0∞) := by
    apply Eventually.of_forall; intro x
    rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa using hsup 0 x)
  have grad (n : ℕ) (h : V) : (∫ x, ‖f n (x+h)-f n x‖) ≤ D*(2:ℝ)^n*‖h‖ := by
    have hh := SchwartzBounds.shifted φ μ (by positivity : 0<(2:ℝ)^n) h
    have hfin : (((D₀*ENNReal.ofReal ((2:ℝ)^n))*‖h‖ₑ)*μ univ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (SchwartzTranslation.derivative_finite φ).ne
        ENNReal.ofReal_ne_top) (by finiteness)) (measure_ne_top μ _)
    have ht := ENNReal.toReal_mono hfin hh
    rw [integral_norm_eq_lintegral_enorm (f:=fun x : V => f n (x+h)-f n x) (((hf n).comp_add_right h).sub (hf n)).aestronglyMeasurable]
    simpa only [f,D,D₀,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤(2:ℝ)^n),
      toReal_enorm,Measure.real,mul_comm,mul_left_comm,mul_assoc] using ht
  obtain ⟨heq,he,hi,hlp,C,hC,htrans⟩ := BandLimit.canonical_density_of_bands (μ:=μ) (ν:=volume)
      f hf hc (Nat.cast_nonneg k) hD A b1 b0 h₁ hbig hbase grad
      (fun u hu B _ hB => SchwartzWeak.dyadic φ hone μ u hu B hB)
  refine ⟨⟨_,he,hi,hlp,C,_,hC,lt_min (by positivity) (by norm_num),htrans⟩,he.trans (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)),?_⟩
  filter_upwards [BandLimit.eventual_abs hf hc A h₁,heq] with x hx hxeq
  have hs := (tendsto_const_nhds (x:=f 0 x)).add hx.of_norm.hasSum.tendsto_sum_nat
  have htel (n : ℕ) : (∑ j ∈ Finset.range n, BandLimit.bands f j x) = f n x - f 0 x :=
    Finset.sum_range_sub (fun j => f j x) n
  rw [← hxeq]
  change Tendsto (fun n => f n x) atTop (𝓝 (BandLimit.total f x))
  change Tendsto (fun n => f 0 x + ∑ j ∈ Finset.range n, BandLimit.bands f j x) atTop (𝓝 (BandLimit.total f x)) at hs
  exact hs.congr fun n => by rw [htel]; abel

theorem of_gain (φ : SchwartzMap V ℝ) (hone : ∫ x, φ x=1) (μ : Measure V)
    [IsFiniteMeasure μ] [μ.WeaklyRegular] (c : ℝ) (hc : 0<c) (A : ℝ≥0)
    (hg : ∀ n : ℕ, bandNorm (delta φ ((2:ℝ)^n)) μ ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)) :
    Regular μ := (data_of_gain φ hone μ c hc A hg).1
end ConditionalPowers.PhysicalBandDensity
