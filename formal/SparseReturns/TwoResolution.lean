import SparseReturns.BlockBudget
import SparseReturns.Blocks

/-!
# One estimate at two resolutions

An arbitrary set of rational witnesses is allowed pointwise. The proof
splits according to whether a full orbit contains at least exp T points.
Both parts are paid for before any arithmetic selection.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {b L : ℕ} {T η : ℝ}

def fastOrbitApproximation (T η : ℝ) (L b : ℕ) : Set ℝ :=
  {x | ∃ (d : ℕ) (a : ℤ), d.Coprime 6 ∧ d.Coprime a.natAbs ∧
    2^b ≤ d ∧ 4*d ≤ L ∧ (∃ N, exp (η*log d) ≤ (orbit ((a:ℝ)/d) N).card) ∧
    d*|x-(a:ℝ)/d| ≤ exp (-5*exp T)}

theorem fastOrbitApproximation_measurable (T η : ℝ) (L b : ℕ) :
    MeasurableSet (fastOrbitApproximation T η L b) := by
  simp only [fastOrbitApproximation, Set.setOf_exists]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun a => ?_
  have aux (P : Prop) (f : ℝ → Prop) (h : MeasurableSet {x | f x}) :
      MeasurableSet {x | P ∧ f x} := by
    by_cases hp : P
    · simpa only [hp, true_and] using h
    · simp [hp]
  apply aux
  apply aux
  apply aux
  apply aux
  apply aux
  have hc : Continuous (fun x : ℝ => (d:ℝ)*|x-(a:ℝ)/d|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  exact measurableSet_le hc.measurable measurable_const

theorem cheap_blocks (hT : 100 ≤ T) (he : 0 < η) (hb : 16 ≤ b*η)
    (hfit : 8*T < η*side T)
    {x : ℝ} (h : x ∈ fastOrbitApproximation T η L b \ fullApproximation T L) :
    Rich (letters (2*side T) (2^b) x) ((side T:ℝ)^2 * (b*η/16)) := by
  obtain ⟨⟨d,a,hc,ha,hd,hL,⟨N,hN⟩,hx⟩,hsmall⟩ := h
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hq : η*log d ≤ T := by
    by_contra! hu
    exact hsmall ⟨d,a,hdp,hc,ha,hL,⟨N,(exp_le_exp.mpr hu.le).trans hN⟩,hx⟩
  obtain ⟨n,hn,hnL,hm,hs⟩ := block_card hT he hb hd hq hN hfit
  have hy : IntegralReal ((d:ℝ)*((a:ℝ)/d)) :=
    ⟨a, by have hp : 0 < (d:ℝ) := by positivity
           field_simp⟩
  exact blocks_rich hT hdp hc hy hx hn hnL hm
    (hs.trans (Nat.cast_le.mpr (orbit_growth _ _ N)))

theorem two_resolution {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (he : 0 < η) (hb : 16 ≤ b*η)
    (hfit : 8*T < η*side T) (hL : 0 < L) :
    μ.real (fastOrbitApproximation T η L b) ≤
      gridEntropy μ L / (T - log 8) + 64 * gridEntropy μ (2^b) / (b*η) := by
  let f := fastOrbitApproximation T η L b
  let g := fullApproximation T L
  have ht : 0 < T - log 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have hbig : μ.real g ≤ gridEntropy μ L / (T - log 8) :=
    (le_div_iff₀ ht).mpr (full_approximation h₂ h₃ hT hL)
  have hs : MeasurableSet (f \ g) :=
    (fastOrbitApproximation_measurable _ _ _ _).diff (fullApproximation_measurable _ _)
  have hsmall := square_event h₂ h₃ hs (fun _ hx => cheap_blocks hT he hb hfit hx)
    (side_pos hT)
  have hcost : μ.real (f \ g) ≤ 64 * gridEntropy μ (2^b) / (b*η) := by
    apply (le_div_iff₀ (by linarith : 0 < b*η)).mpr
    linarith
  have hsub : f ⊆ g ∪ (f \ g) := by
    intro x hx
    by_cases hu : x ∈ g
    · exact Or.inl hu
    · exact Or.inr ⟨hx,hu⟩
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hbig hcost))

end
end SparseReturns
