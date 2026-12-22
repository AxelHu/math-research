import EntropySecondOrder.Trial

/-!
# A single integrated test inequality for a true finite channel

Only the limiting cost of the chosen tests has to be measurable.
The trial costs at finite degree need not be integrated.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)

variable {F : ℝ → Ω → H} {s : ℝ}

theorem excess_limit (hs : 0 ≤ s) (hF : ∀ t, (S.table t).Test (F t))
    (hi : Integrable (fun t => S.penalty s (F t))) :
    Tendsto (fun d => ∫ t, max ((S.path d).f s t - S.penalty s (F t)) 0)
      atTop (𝓝 0) := by
  let R := fun d t => max ((S.path d).f s t - S.penalty s (F t)) 0
  let b := fun t => exp (2*s) * S.profile.f t
  have hb : Integrable b := (profile_integrable S.profile).const_mul _
  have hu (d : ℕ) : Integrable (R d) :=
    (((S.path d).intF s).sub hi).sup (integrable_zero _ _ _)
  have hl (d : ℕ) (t : ℝ) : ‖R d t‖ ≤ b t := by
    have he := S.error_bound d hs t
    rw [Real.norm_of_nonneg (show 0 ≤ R d t from le_max_right _ _)]
    exact max_le ((sub_le_self _ (S.trial_nonneg s t (hF t))).trans he)
      (mul_nonneg (exp_pos _).le (S.profile.nonneg t))
  have he := tendsto_integral_filter_of_dominated_convergence
    (F := R) (f := fun _ => (0:ℝ)) b
    (Eventually.of_forall fun d => (hu d).aestronglyMeasurable)
    (Eventually.of_forall fun d => Eventually.of_forall (hl d)) hb
    (Eventually.of_forall fun t => S.vanishing_excess s t (hF t))
  rw [integral_zero] at he
  exact he

theorem test_comparison {c : ℝ} (hc : 63 ≤ c) (hs : 0 ≤ s)
    (hF : ∀ t, (S.table t).Test (F t))
    (hi : Integrable (fun t => S.penalty s (F t))) :
    exp (2*s) * splice c (exp (entropy S.w S.Z)) ≤
      splice c (exp (∫ t, S.penalty s (F t))) := by
  let q := fun t => S.penalty s (F t)
  let R := fun d t => max ((S.path d).f s t - q t) 0
  have hu (d : ℕ) : Integrable (R d) :=
    (((S.path d).intF s).sub hi).sup (integrable_zero _ _ _)
  have hbound (d : ℕ) : (S.path d).mass s ≤ (∫ t, q t) + ∫ t, R d t := by
    refine le_trans ?_ (integral_add (show Integrable q from hi) (hu d)).le
    apply integral_mono ((S.path d).intF s) (hi.add (hu d))
    intro t
    change (S.path d).f s t ≤ q t + max ((S.path d).f s t - q t) 0
    linarith only [le_max_left ((S.path d).f s t - q t) 0]
  have h₁ : (1:ℝ) < c := by linarith only [hc]
  have ht : Tendsto (fun d => (∫ t, q t) + ∫ t, R d t) atTop (𝓝 (∫ t, q t)) := by
    simpa only [add_zero] using (S.excess_limit hs hF hi).const_add (∫ t, q t)
  apply ge_of_tendsto' ((splice_continuous (zero_lt_one.trans h₁)).continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp ht))
  intro d
  apply (S.comparison d hs hc).trans
  exact (splice_increasing h₁).monotoneOn
    (one_le_exp_iff.mpr ((S.path d).mass_nonneg s))
    (one_le_exp_iff.mpr (((S.path d).mass_nonneg s).trans (hbound d)))
    (exp_le_exp.mpr (hbound d))

end Signal
end EntropySecondOrder
