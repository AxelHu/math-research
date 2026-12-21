import TerminalDensity.Profile
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Simultaneous subsequential limits of the primitives of countably many profiles. -/

open Set Filter Topology
open scoped NNReal
noncomputable section
namespace TerminalDensity.LocalAdd

/-- The derivative of a pointwise limit of primitives represents that limit.
Monotonicity and the Lipschitz bound hold globally, so the usual value of
`deriv` at points of nondifferentiability already lies in the required range. -/
theorem profile_of_prim_limit {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ n, Profile (f n))
    (hF : ∀ x, Tendsto (fun n => prim (f n) x) atTop (𝓝 (F x))) :
    Profile (deriv F) ∧ prim (deriv F) = F := by
  have hzero : F 0 = 0 := tendsto_nhds_unique (hF 0) (by simp)
  have hmono : Monotone F := by
    intro x y hxy
    apply le_of_tendsto_of_tendsto' (hF x) (hF y)
    intro n
    rw [← sub_nonneg, (hf n).diff]
    exact intervalIntegral.integral_nonneg hxy (fun t _ => (hf n).nn t)
  have hlip : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto' ((hF x).dist (hF y)) fun n => (hf n).lip.dist_le_mul x y
  refine ⟨⟨measurable_deriv F, fun _ => hmono.deriv_nonneg, ?_⟩, ?_⟩
  · intro x
    have h := norm_deriv_le_of_lipschitz (x₀ := x) hlip
    rw [Real.norm_eq_abs, NNReal.coe_one] at h
    exact (le_abs_self _).trans h
  · funext x
    have hac : AbsolutelyContinuousOnInterval F 0 x :=
      hlip.lipschitzOnWith.absolutelyContinuousOnInterval
    rw [prim, hac.integral_deriv_eq_sub, hzero, sub_zero]

private theorem cauchy_from_rationals {f : ℕ → ℝ → ℝ} (hf : ∀ n, Profile (f n))
    (hq : ∀ q : ℚ, CauchySeq (fun n => prim (f n) (q : ℝ))) (x : ℝ) :
    CauchySeq (fun n => prim (f n) x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨q, hqdist⟩ := Metric.denseRange_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) x _ he
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hq q) _ he
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hleft := (hf m).lip.dist_le_mul x (q : ℝ)
  have hright := (hf n).lip.dist_le_mul (q : ℝ) x
  simp only [NNReal.coe_one, one_mul] at hleft hright
  rw [dist_comm _ x] at hright
  apply lt_of_le_of_lt (dist_triangle4 _ (prim (f m) (q : ℝ)) (prim (f n) (q : ℝ)) _)
  linarith only [hleft, hright, hN m hm n hn, hqdist]

/-- A single subsequence works simultaneously at every real argument and for
every member of the countable family. The product is indexed by layers and
rational points, with a separate compact interval at each coordinate. -/
theorem profile_subsequence_all {ι : Type} [Countable ι] {f : ι → ℕ → ℝ → ℝ}
    (hf : ∀ i n, Profile (f i n)) :
    ∃ (s : ℕ → ℕ) (g : ι → ℝ → ℝ), StrictMono s ∧ (∀ i, Profile (g i)) ∧
      ∀ i x, Tendsto (fun n => prim (f i (s n)) x) atTop (𝓝 (prim (g i) x)) := by
  let Y (n : ℕ) (j : ι × ℚ) := prim (f j.1 n) (j.2 : ℝ)
  have hc : IsCompact {v : ι × ℚ → ℝ | ∀ j, v j ∈ Icc (-|(j.2 : ℝ)|) |(j.2 : ℝ)|} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hY (n : ℕ) (j : ι × ℚ) : Y n j ∈ Icc (-|(j.2 : ℝ)|) |(j.2 : ℝ)| := by
    apply abs_le.mp
    simpa only [Y, Real.dist_eq, prim_zero, sub_zero, NNReal.coe_one, one_mul] using
      (hf j.1 n).lip.dist_le_mul (j.2 : ℝ) 0
  obtain ⟨a, _, s, hs, ha⟩ := hc.tendsto_subseq (x := Y) hY
  have hlim (i : ι) (x : ℝ) : ∃ y, Tendsto (fun n => prim (f i (s n)) x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchy_from_rationals (fun n => hf i (s n))
    exact fun q => (tendsto_pi_nhds.mp ha (i, q)).cauchySeq
  choose F hF using hlim
  have rep (i : ι) := profile_of_prim_limit (fun n => hf i (s n)) (hF i)
  refine ⟨s, fun i => deriv (F i), hs, fun i => (rep i).1, ?_⟩
  intro i x
  rw [(rep i).2]
  exact hF i x

/-- The observation interval also contains every reflected coordinate. -/
theorem profile_subsequence {ι : Type} [Countable ι] {f : ι → ℕ → ℝ → ℝ}
    (hf : ∀ i n, Profile (f i n)) :
    ∃ (s : ℕ → ℕ) (g : ι → ℝ → ℝ), StrictMono s ∧ (∀ i, Profile (g i)) ∧
      ∀ i, ∀ x ∈ Icc (0 : ℝ) 2,
        Tendsto (fun n => prim (f i (s n)) x) atTop (𝓝 (prim (g i) x)) := by
  obtain ⟨s, g, hs, hg, ht⟩ := profile_subsequence_all hf
  exact ⟨s, g, hs, hg, fun i x _ => ht i x⟩

end TerminalDensity.LocalAdd
