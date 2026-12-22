import EntropySlopes.Gaussian.Exhaustion
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Energy of a self-convolution without a bound on the support

We first exhaust the fourfold product, retaining the same moment bound
at every radius. The pushforward step uses the additive convolution
of measures, including any atoms on the diagonal.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ} {s C δ : ℝ}

theorem normDiff_bound {X : Ω → Fin d → ℝ} (hm : Measurable X)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ha : HasNoiseData d B)
    (hs : 0 < s) (hC : 0 < C) (hf : DyadicBound X μ s C)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    (∫⁻ p, ENNReal.ofReal (normDiff X p)^(-s) ∂(μ.prod μ).prod (μ.prod μ)) ≤
      ((μ.prod μ).prod (μ.prod μ)) Set.univ +
        ENNReal.ofReal (ceiling d B s C δ (μ.real Set.univ)) := by
  have h := setLIntegral_iUnion_of_directed
    (μ := (μ.prod μ).prod (μ.prod μ))
    (fun p => ENNReal.ofReal (normDiff X p)^(-s)) (boxes_mono X).directed_le
  rw [boxes_cover, Measure.restrict_univ] at h
  rw [h]
  refine iSup_le fun n => ?_
  rw [box_radius hm μ]
  have hM : (μ.restrict (window X n)).real Set.univ ≤ μ.real Set.univ := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (Set.subset_univ _)
  refine (radius_bound _ _ hM ha hs hC (clipped_Frostman hm μ hf n) hδ hd hg).trans
    (add_le_add ?_ le_rfl)
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact Measure.restrict_le_self _

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]

def rieszEnergy (s : ℝ) (ν : Measure E) :=
  ∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖ ^ (-s) ∂ν.prod ν

theorem rieszEnergy_self (μ : Measure E) [IsFiniteMeasure μ] (s : ℝ) :
    rieszEnergy s (μ ∗ μ) =
      ∫⁻ p, ENNReal.ofReal ‖p.1.1 + p.1.2 - (p.2.1 + p.2.2)‖ ^ (-s)
        ∂(μ.prod μ).prod (μ.prod μ) := by
  have h : Measurable (fun p : E × E => ENNReal.ofReal ‖p.1-p.2‖ ^ (-s)) :=
    (measurable_fst.sub measurable_snd).norm.ennreal_ofReal.pow_const _
  rw [rieszEnergy, Measure.conv, Measure.map_prod_map _ _ measurable_add measurable_add,
    lintegral_map h (measurable_add.prodMap measurable_add)]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem infinite_on_diagonal (hs : 0 < s) (x : E) :
    ENNReal.ofReal ‖x - x‖ ^ (-s) = ⊤ := by
  rw [sub_self,norm_zero,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs)]

end EntropySlopes.Gaussian
