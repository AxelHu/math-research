import ConditionalPowers.GPLinearObservation
import ConditionalPowers.ProductProjection
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! The one-factor product presentation of the 169-map law.
Its normalized address law agrees with the original coding measure. -/

noncomputable section
set_option maxHeartbeats 1100000
namespace ConditionalPowers.GPProductModel
open Set Function GaussianPins MeasureTheory Metric
open BernoulliPrepend RealStopGeometry GPLinearObservation
open FibreMeasure OriginalGPDarkLaw

abbrev Letters (_ : Unit) := Fin 169
abbrev T (_ : Unit) := ℂ
abbrev X := Unit → ℂ

def e : X ≃L[ℝ] ℂ := ContinuousLinearEquiv.funUnique Unit ℝ ℂ

abbrev p : ∀ i, Measure (Letters i) := fun _ => GaussianPins.symbol 169
def code : ∀ i, (ℕ → Letters i) → T i := fun _ => tiny.code
def b : ∀ i, Letters i → T i := fun _ => tiny.digit
def L : ∀ i, Letters i → T i →L[ℝ] T i :=
  fun _ _ => ContinuousLinearMap.mul ℝ ℂ tiny.b⁻¹
def d : ∀ i, Letters i → ℝ := fun _ _ => Real.log tiny.N

theorem weights (i : Unit) (a : Letters i) : 0 < p i {a} := by
  change 0 < GaussianPins.symbol 169 {a}
  rw [GaussianPins.symbol,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

theorem recurrence (i : Unit) (x : ℕ → Letters i) :
    code i x = b i (x 0) + L i (x 0) (code i (fun j => x (j+1))) :=
  tiny.shift x

theorem scales (i : Unit) (a : Letters i) : 0 < d i a := Real.log_pos tiny.hN

theorem norms (i : Unit) (a : Letters i) (x : T i) :
    ‖L i a x‖ = Real.exp (-d i a) * ‖x‖ := by
  change ‖tiny.b⁻¹ * x‖ = Real.exp (-Real.log tiny.N) * ‖x‖
  rw [norm_mul,norm_inv,tiny.hb,Real.exp_neg,Real.exp_log tiny.pos]

theorem coded : Continuous (RealStopGeometry.eval code) :=
  continuous_pi fun i => tiny.code_continuous.comp (continuous_apply i)

theorem span (i : Unit) : affineSpan ℝ (range (code i)) = ⊤ := by
  change affineSpan ℝ (range tiny.code) = ⊤
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ ℂ ℂ]
  let V := vectorSpan ℝ (range tiny.code)
  have sub (a b : Fin 169) : GaussianPins.grid 6 a - GaussianPins.grid 6 b ∈ V := by
    let w := fun a : Fin 169 => fun j : ℕ => if j = 0 then a else 0
    have mem : tiny.code (w a) - tiny.code (w b) ∈ V :=
      vsub_mem_vectorSpan ℝ (mem_range_self (w a)) (mem_range_self (w b))
    rw [tiny.shift (w a),tiny.shift (w b)] at mem
    change tiny.digit a - tiny.digit b ∈ V
    simpa [System.step,w] using mem
  obtain ⟨a,ha⟩ := grid_surj (m:=6) (a:=0) (b:=0) (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := grid_surj (m:=6) (a:=1) (b:=0) (by norm_num) (by norm_num)
  obtain ⟨c,hc⟩ := grid_surj (m:=6) (a:=0) (b:=1) (by norm_num) (by norm_num)
  have one : (1 : ℂ) ∈ V := by
    have eq : grid 6 b - grid 6 a = 1 := by rw [ha,hb]; apply Complex.ext <;> norm_num
    exact eq ▸ sub b a
  have I : Complex.I ∈ V := by
    have eq : grid 6 c - grid 6 a = Complex.I := by rw [ha,hc]; apply Complex.ext <;> norm_num
    exact eq ▸ sub c a
  apply top_unique
  intro z _
  have mem := V.add_mem (V.smul_mem z.re one) (V.smul_mem z.im I)
  have eq : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,mul_one,Complex.real_smul,Complex.re_add_im]
  exact eq ▸ mem

def law : Measure X := (addressLaw p).map (RealStopGeometry.eval code)
instance : IsProbabilityMeasure law :=
  Measure.isProbabilityMeasure_map coded.measurable.aemeasurable

theorem identity : law.map e = tiny.natural := by
  have addr : addressLaw p = Measure.infinitePi (fun _ : Unit => productLaw 169) :=
    Measure.infinitePi_map_curry (fun (_ : Unit) (_ : ℕ) => GaussianPins.symbol 169)
  rw [law,addr,Measure.map_map e.continuous.measurable coded.measurable]
  change (Measure.infinitePi (fun _ : Unit => productLaw 169)).map
    (tiny.code ∘ (fun x => x ())) = tiny.natural
  rw [← Measure.map_map tiny.code_continuous.measurable (measurable_pi_apply ()),
    Measure.infinitePi_map_eval]
  rfl

theorem product : law = tiny.natural.map e.symm := by
  rw [← identity,Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    e.symm_comp_self,Measure.map_id]

theorem sourceED : exactLocal law exponent := by
  rw [product]
  exact OriginalBiLipDimension.image _ e.symm e.symm.lipschitz
    e.symm.antilipschitz OriginalGPDarkLaw.source.2

theorem observation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (M : X →L[ℝ] Y) :
    exactLocal (law.map M) (label M) := by
  rw [product,Measure.map_map M.continuous.measurable e.symm.continuous.measurable,
    ← precompose M e.symm.toContinuousLinearMap e.symm.surjective]
  exact projected (M.comp e.symm.toContinuousLinearMap)

end ConditionalPowers.GPProductModel
