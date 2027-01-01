import Slices.Prefixes

/-! # Averaging the change of parameters without choosing singular vectors -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Shear

open Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure]

def window (μ : Measure E) (R : ℝ) := μ.restrict (closedBall 0 R)

instance finite_window (R : ℝ) : IsFiniteMeasure (window μ R) := by
  constructor
  rw [window,Measure.restrict_apply_univ]
  exact measure_closedBall_lt_top

theorem sliding (S : E →ₗ[ℝ] F) (T : F →ₗ[ℝ] E) (G : F →ₗ[ℝ] F)
    (hG : 0 < G.det) (he : ∀ z, S (T z) = G z) {r : ℝ}
    (hb : ∀ z, ‖z‖ ≤ r → ‖T z‖ ≤ 1) (R : ℝ) {V : Set F} (hV : MeasurableSet V) :
    window μ R (S ⁻¹' V) * ν (closedBall 0 r) ≤
      ENNReal.ofReal (G.det)⁻¹ * ν V * μ (closedBall 0 (R+1)) := by
  let W := (fun p : E × F ↦ S (p.1+T p.2)) ⁻¹' V
  have hw : MeasurableSet W := S.continuous_of_finiteDimensional.measurable.comp
    (measurable_fst.add (T.continuous_of_finiteDimensional.measurable.comp measurable_snd)) hV
  have low (z : F) (hz : z ∈ closedBall 0 r) :
      window μ R (S ⁻¹' V) ≤ window μ (R+1) ((fun x ↦ (x,z)) ⁻¹' W) := by
    rw [window,window,Measure.restrict_apply' measurableSet_closedBall,
      Measure.restrict_apply' measurableSet_closedBall,← measure_preimage_add_right μ (T z)]
    refine measure_mono fun x hx ↦ ⟨hx.1,?_⟩
    have hu := hx.2
    rw [mem_closedBall,dist_zero_right] at hu hz ⊢
    have hh := (norm_sub_le (x+T z) (T z)).trans (add_le_add hu (hb z hz))
    rwa [add_sub_cancel_right] at hh
  have high (x : E) : window ν r (Prod.mk x ⁻¹' W) ≤ ENNReal.ofReal (G.det)⁻¹ * ν V := by
    have hm : Prod.mk x ⁻¹' W = G ⁻¹' ((fun z ↦ z + S x) ⁻¹' V) := by
      ext z
      simp only [W,mem_preimage,map_add,he,add_comm (S x)]
    refine (Measure.restrict_le_self (μ := ν) (s := closedBall 0 r) _).trans_eq ?_
    rw [hm,ν.addHaar_preimage_linearMap hG.ne',measure_preimage_add_right,abs_of_pos (inv_pos.mpr hG)]
  refine le_trans (b := ((window μ (R+1)).prod (window ν r)) W) ?_ ?_
  · rw [Measure.prod_apply_symm hw]
    unfold window
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall low
  rw [Measure.prod_apply hw]
  unfold window
  rw [← setLIntegral_const]
  exact lintegral_mono high

end Shear

section Tube

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]

def cost (μ : Measure (L → Space I)) (ν : Measure (Space (Fin r))) (R ρ : ℝ) :=
  μ (closedBall 0 (R+1)) / ν (closedBall 0 (margin ρ))

omit [LinearOrder I] [BorelSpace (Space I)] [BorelSpace (Space (Fin r))] in
theorem cost_finite (R : ℝ) (hh : ρ < 1/2) : cost μ ν R ρ ≠ ∞ :=
  ENNReal.div_ne_top measure_closedBall_lt_top.ne
    (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds 0 (margin_pos hh))).ne'

include hρ hl hA

lemma tube (hh : ρ < 1/2) (ho : ω ∈ box w) (ht : τ ∈ box w) (hne : ω n ≠ τ n)
    (X : Frame I r) (R ε : ℝ) :
    window μ R {b | dist (position A b X ω) (position A b X τ) ≤ ε} ≤
      (ν (closedBall 0 ε) * cost μ ν R ρ) * ENNReal.ofReal (X.jacobian (matrices A w))⁻¹ := by
  obtain ⟨T,G,he,hb,hg⟩ := section_exists hρ hl hA hh ho ht hne X
  have hp : 0 < G.det := hg.symm ▸ X.jacobian_pos (matrices A w)
  have heq : {b | dist (position A b X ω) (position A b X τ) ≤ ε} =
      pair hρ hl hA X ω τ ⁻¹' closedBall 0 ε := by
    ext b
    simp only [mem_setOf_eq,mem_preimage,mem_closedBall,sub_zero,pair_apply,dist_eq_norm]
  rw [heq]
  have hi := sliding μ ν _ T G hp he hb R (measurableSet_closedBall (x := 0) (ε := ε))
  have hu : ν (closedBall 0 (margin ρ)) ≠ 0 :=
    (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds 0 (margin_pos hh))).ne'
  apply (ENNReal.mul_le_mul_iff_left hu measure_closedBall_lt_top.ne).mp
  refine hi.trans_eq ?_
  rw [hg,cost]
  generalize ν (closedBall 0 ε) = a
  generalize μ (closedBall 0 (R+1)) = b
  rw [mul_right_comm _ (ENNReal.ofReal _) (ν _),mul_assoc a,
    ENNReal.div_mul_cancel hu measure_closedBall_lt_top.ne]
  ac_rfl

variable [MeasurableSpace L] [MeasurableSingletonClass L]

lemma joint (X : Frame I r) :
    Measurable (Function.uncurry (fun b ↦ position A b X)) := by
  apply measurable_uncurry_of_continuous_of_measurable _ (fun _ ↦ position_meas hρ hl hA _ X)
  intro ω
  exact (X.read.comp (code hρ hl (A := linear A) hA ω)).continuous_of_finiteDimensional

end Tube

end Slices
end
