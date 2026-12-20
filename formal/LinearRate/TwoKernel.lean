import LinearRate.TwoDensity

/-! The crossing probability after the update as an integral over the
original pair, with no enumeration of the internal rank. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter

variable {X : Type*} [Lattice X] [MeasurableSpace X] (μ : ProbabilityMeasure X)

def kernel (z : X × X) : ℝ := bit (crossings X) z * keep μ z.2 * keep μ z.1

theorem kernel_integrable (hm : MeasurableSet (crossings X)) :
    Integrable (kernel μ) (pairLaw μ) := by
  have hk := keep_measurable μ hm
  have hm' : Measurable (kernel μ) :=
    ((measurable_const.indicator hm).mul (hk.comp measurable_snd)).mul (hk.comp measurable_fst)
  refine bounded_integrable (a := 0) (b := 1) hm' (fun z => ?_) (fun z => ?_) _
  · exact mul_nonneg (mul_nonneg (bit_nonneg _ _) (keep_nonneg μ _)) (keep_nonneg μ _)
  exact mul_le_one₀ (mul_le_one₀ (bit_le _ _) (keep_nonneg μ _) (keep_le μ _))
    (keep_nonneg μ _) (keep_le μ _)

variable [OrderTop X] (D : Dimension X) (op : Operations X)

theorem degree_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (x : X) :
    degree (op.uncross μ) Set.univ x =
      ∫ y, bit (crossings X) (x,y) * keep μ y ∂(μ : Measure X) := by
  have hs := neighbors_measurable (D.measurable_crossings op hd) MeasurableSet.univ x
  have ho (y : X) (hy : y ∉ interiorSet D) : bit (neighbors Set.univ x) y = 0 :=
    Set.indicator_of_notMem (show y ∉ neighbors Set.univ x from
      fun hz => hy (data D h hz.2).2.1) _
  have hh := density μ D op hd h (bit (neighbors Set.univ x)) (measurable_const.indicator hs)
    (bit_nonneg _) (bit_le _) ho
  rw [bit_mass hs] at hh
  simp_rw [show ∀ y, bit (crossings X) (x,y) = bit (neighbors Set.univ x) y from
    fun y => congrFun (row_bit x) y]
  exact hh

theorem prob_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    prob (op.uncross μ) = ∫ z, kernel μ z ∂pairLaw μ := by
  have hm := D.measurable_crossings op hd
  let ν := op.uncross μ
  rw [← degree_mean ν hm, density μ D op hd h (degree ν Set.univ)
    (degree_measurable ν hm MeasurableSet.univ) (degree_nonneg ν) (degree_le ν)
    (fun _ hx => degree_zero D ν h hx), pairLaw, integral_prod _ (kernel_integrable μ hm)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change degree (op.uncross μ) Set.univ x * keep μ x =
    ∫ y, bit (crossings X) (x,y) * keep μ y * keep μ x ∂(μ : Measure X)
  rw [degree_step μ D op hd h, integral_mul_const]

end LinearRate.RankTwo
