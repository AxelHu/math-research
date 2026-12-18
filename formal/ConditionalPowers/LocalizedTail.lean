import ConditionalPowers.SchwartzEnvelope
import ConditionalPowers.RapidTail
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Localization of a smoothed observed law. Its exterior L¹ mass
inherits the Schwartz tail, with the exact Haar change of scale. -/
noncomputable section
namespace ConditionalPowers.LocalizedTail

open MeasureTheory Metric Set SchwartzEnvelope RapidTail
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def smoothed (g : V → ℂ) (μ : Measure V) (x : V) := ∫ y, g (x-y) ∂μ

theorem smoothed_exterior (g : V → ℂ) (hg : Measurable g)
    (μ : Measure V) [SFinite μ] (c : V) (r s : ℝ)
    (hμ : ∀ᵐ y ∂μ, dist y c≤r) :
    (∫⁻ x in (closedBall c (r+s))ᶜ, ‖smoothed g μ x‖ₑ) ≤
      (∫⁻ z in (closedBall (0:V) s)ᶜ, ‖g z‖ₑ) * μ univ := by
  let E := (closedBall c (r+s))ᶜ
  let T := (closedBall (0:V) s)ᶜ
  let K (z : V) := ‖g z‖ₑ
  have hK : Measurable K := hg.enorm
  have hT : MeasurableSet T := isClosed_closedBall.measurableSet.compl
  have hC : Measurable (Function.uncurry (fun (x y : V) => K (x-y))) :=
    hK.comp (measurable_fst.sub measurable_snd)
  refine (lintegral_mono (fun x => enorm_integral_le_lintegral_enorm (fun y => g (x-y)))).trans ?_
  change (∫⁻ x in E, ∫⁻ y, K (x-y) ∂μ) ≤ (∫⁻ z in T,K z)*μ univ
  rw [lintegral_lintegral_swap hC.aemeasurable,← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hμ] with y hy
  calc
    _ ≤ ∫⁻ x in E, T.indicator K (x-y) := by
      apply setLIntegral_mono' isClosed_closedBall.measurableSet.compl
      intro x hx
      have hd : x-y∈T := by
        change x-y ∉ closedBall 0 s
        rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
        intro hxy
        exact hx (mem_closedBall.mpr ((dist_triangle x y c).trans (by linarith)))
      rw [indicator_of_mem hd]
    _ ≤ ∫⁻ x : V, T.indicator K (x-y) := setLIntegral_le_lintegral _ _
    _ = _ := by
      have hp : MeasurePreserving (fun x : V => x-y) volume volume := by
        exact measurePreserving_sub_right (volume : Measure V) y
      rw [← lintegral_map (hK.indicator hT) hp.measurable,hp.map_eq,lintegral_indicator hT]

def dilated (g : V → ℂ) (a : ℝ) (x : V) := ((a^Module.finrank ℝ V:ℝ):ℂ) * g (a • x)

theorem dilated_exterior (g : V → ℂ) (hg : Measurable g)
    {a : ℝ} (ha : 0<a) (s : ℝ) :
    (∫⁻ z in (closedBall (0:V) s)ᶜ, ‖dilated g a z‖ₑ) =
      ∫⁻ z in (closedBall (0:V) (a*s))ᶜ, ‖g z‖ₑ := by
  let d := Module.finrank ℝ V
  let S := (closedBall (0:V) s)ᶜ
  let T := (closedBall (0:V) (a*s))ᶜ
  let K := T.indicator (fun z => ‖g z‖ₑ)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet.compl
  have hT : MeasurableSet T := isClosed_closedBall.measurableSet.compl
  have hK : Measurable K := hg.enorm.indicator hT
  have hcont : Continuous (fun z : V => a • z) := continuous_const.smul continuous_id
  have shape (z : V) : (a • z)∈T ↔ z∈S := by
    simp only [T,S,mem_compl_iff,mem_closedBall,dist_zero_right,norm_smul_of_nonneg ha.le,
      mul_le_mul_iff_of_pos_left ha]
  calc
    _ = ∫⁻ z : V, S.indicator (fun z => ‖dilated g a z‖ₑ) z := (lintegral_indicator hS _).symm
    _ = ENNReal.ofReal (a^d) * (∫⁻ z : V, K (a • z)) := by
      calc
        _ = ∫⁻ z : V, ENNReal.ofReal (a^d) * K (a • z) := by
          apply lintegral_congr
          intro z
          by_cases hz : z∈S
          · rw [indicator_of_mem hz,show K (a • z) = ‖g (a • z)‖ₑ from indicator_of_mem (shape z |>.mpr hz) _,
              dilated,← ofReal_norm_eq_enorm,norm_mul,Complex.norm_real,
              Real.norm_of_nonneg (by positivity),ENNReal.ofReal_mul (by positivity),ofReal_norm_eq_enorm]
          · rw [indicator_of_notMem hz,show K (a • z)=0 from indicator_of_notMem (mt (shape z).mp hz) _,
              mul_zero]
        _ = _ := lintegral_const_mul _ (hK.comp hcont.measurable)
    _ = _ := by
      rw [← lintegral_map hK hcont.measurable,Measure.map_addHaar_smul _ ha.ne',
        abs_of_nonneg (by positivity),lintegral_smul_measure,smul_eq_mul,← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),ENNReal.ofReal_one,one_mul,lintegral_indicator hT]

theorem smoothed_schwartz_tail_uniform (g : SchwartzMap V ℂ) (k : ℕ) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ (μ : Measure V) [SFinite μ]
      (c : V) (r s : ℝ) (_ : 0≤s) (_ : ∀ᵐ y ∂μ, dist y c≤r)
      (a : ℝ), 0<a →
      (∫⁻ x in (closedBall c (r+s))ᶜ, ‖smoothed (dilated g a) μ x‖ₑ) ≤
        C * ENNReal.ofReal (((1+a*s)^k)⁻¹) * μ univ := by
  let N := Module.finrank ℝ V+1+k
  obtain ⟨B,hB,hEnv⟩ := schwartz_envelope g N
  let C := ENNReal.ofReal B * tailBase V
  refine ⟨C,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tailBase_finite (V:=V)),?_⟩
  intro μ _ c r s hs hμ a ha
  have hm : Measurable (dilated g a) := by
    unfold dilated
    exact (continuous_const.mul (g.continuous.comp (continuous_const.smul continuous_id))).measurable
  refine (smoothed_exterior _ hm μ c r s hμ).trans ?_
  rw [dilated_exterior g g.continuous.measurable ha]
  apply mul_le_mul_left
  calc
    _ ≤ ∫⁻ z in (closedBall (0:V) (a*s))ᶜ, ENNReal.ofReal B *
        ENNReal.ofReal (((1+‖z‖)^N)⁻¹) := by
      apply lintegral_mono
      intro z
      change ‖g z‖ₑ ≤ ENNReal.ofReal B*ENNReal.ofReal (((1+‖z‖)^N)⁻¹)
      rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_mul hB, ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (hEnv z)
    _ = ENNReal.ofReal B*(∫⁻ z in (closedBall (0:V) (a*s))ᶜ,
        ENNReal.ofReal (((1+‖z‖)^N)⁻¹)) := lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal B*(ENNReal.ofReal (((1+a*s)^k)⁻¹)*tailBase V) :=
      mul_le_mul_right (polynomial_tail (V:=V) (mul_nonneg ha.le hs) k) _
    _ = _ := by dsimp only [C]; ac_rfl

theorem smoothed_schwartz_tail (g : SchwartzMap V ℂ) (μ : Measure V) [SFinite μ]
    (c : V) (r s : ℝ) (hs : 0≤s) (hμ : ∀ᵐ y ∂μ, dist y c≤r) (k : ℕ) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∀ (a : ℝ), 0<a →
      (∫⁻ x in (closedBall c (r+s))ᶜ, ‖smoothed (dilated g a) μ x‖ₑ) ≤
        C * ENNReal.ofReal (((1+a*s)^k)⁻¹) * μ univ := by
  obtain ⟨C,hC,H⟩ := smoothed_schwartz_tail_uniform g k
  exact ⟨C,hC,H μ c r s hs hμ⟩

end ConditionalPowers.LocalizedTail
