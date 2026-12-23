import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectMixed

/-! Finite spatial jets distinguish parameters. The compact set of base
points may meet the boundary of the test domain. -/

/-! Scalar extension of #246, DirectJet. -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {K : Set 𝕜} {Ψ : 𝕜 × P → 𝕜}

/-- Nonvanishing somewhere of a tangent field gives a nonzero detector
at every base point, including at its zeros. -/
theorem exists_jet_detector (hc : IsPreconnected K)
    (ha : ∀ x ∈ K, AnalyticAt 𝕜 Ψ (x, 0)) {u : P}
    (hn : ∃ t ∈ K, direction (0, u) Ψ (t, 0) ≠ 0) {x : 𝕜} (hx : x ∈ K) :
    ∃ j, direction (0, u) (directJet j Ψ) (x, 0) ≠ 0 := by
  let φ := fun y : 𝕜 => direction (0, u) Ψ (y, 0)
  have hf : AnalyticOnNhd 𝕜 φ K := by
    intro y hy
    exact (direction_analyticAt (0, u) (ha y hy)).comp (f := fun t : 𝕜 => (t, (0 : P)))
      (analyticAt_id.prod analyticAt_const)
  by_contra! h
  have hz : analyticOrderAt φ x = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf x hx)).mpr
    intro j _
    exact (directJet_eq (direction_analyticAt (0, u) (ha x hx)) j).symm.trans
      ((direction_jet u (ha x hx) j).symm.trans (h j))
  have he := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx
    (analyticOrderAt_eq_top.mp hz)
  obtain ⟨t, ht, hne⟩ := hn
  exact hne (he ht)

/-- Uniform finite-jet lower Lipschitz bound for a jointly analytic family
with injective parameter differential in the space of functions on K. -/
theorem uniform_analytic_jets [FiniteDimensional 𝕜 P]
    (hk : IsCompact K) (hc : IsPreconnected K)
    (ha : ∀ x ∈ K, AnalyticAt 𝕜 Ψ (x, 0))
    (hn : ∀ u : P, u ≠ 0 → ∃ t ∈ K, direction (0, u) Ψ (t, 0) ≠ 0) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧ ∀ x ∈ K, ∀ p q : P, ‖p‖ < r → ‖q‖ < r →
      ∃ j ≤ n, r * ‖q - p‖ ≤
        ‖iteratedDeriv j (fun t => Ψ (t, q)) x - iteratedDeriv j (fun t => Ψ (t, p)) x‖ := by
  have he : ∀ᶠ p : P in 𝓝 0, ∀ x ∈ K, AnalyticAt 𝕜 Ψ (x, p) := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    exact (continuous_swap.tendsto (0, x)).eventually (ha x hx).eventually_analyticAt
  obtain ⟨R, hr, hR⟩ := Metric.mem_nhds_iff.mp he
  have hA (x : 𝕜) (hx : x ∈ K) (p : P) (hp : ‖p‖ < R) : AnalyticAt 𝕜 Ψ (x, p) :=
    hR (show p ∈ ball (0 : P) R by simpa using hp) x hx
  let F := fun j x p => directJet j Ψ (x, p)
  let D := fun j x p => (fderiv 𝕜 (directJet j Ψ) (x, p)).comp
    (ContinuousLinearMap.inr 𝕜 𝕜 P)
  have hd (j : ℕ) (x : 𝕜) (hx : x ∈ K) (p : P) (hp : ‖p‖ < R) :
      HasFDerivAt (F j x) (D j x p) p :=
    (directJet_analyticAt (hA x hx p hp) j).differentiableAt.hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right x p)
  have hcont (j : ℕ) (x : 𝕜) (hx : x ∈ K) (u : P) : ContinuousAt
      (fun z : (𝕜 × P) × P => D j z.1.1 z.2 z.1.2) ((x, u), 0) := by
    change ContinuousAt (fun z : (𝕜 × P) × P =>
      fderiv 𝕜 (directJet j Ψ) (z.1.1, z.2) (0, z.1.2)) ((x, u), 0)
    have h := (directJet_analyticAt (ha x hx) j).fderiv.continuousAt
    exact (h.comp (f := fun z : (𝕜 × P) × P => (z.1.1, z.2))
      (continuous_fst.fst.prodMk continuous_snd).continuousAt).clm_apply
      (continuous_const.prodMk continuous_fst.snd).continuousAt
  obtain ⟨n, r, hr', h⟩ := uniform_finite_observations K hk F D hr hd hcont
    (fun _ hx u hu => exists_jet_detector hc ha (hn u hu) hx)
  refine ⟨n, min r R, lt_min hr' hr, ?_⟩
  intro x hx p q hp hq
  obtain ⟨j, hj, hb⟩ := h x hx p q (lt_min_iff.mp hp).1 (lt_min_iff.mp hq).1
  refine ⟨j, hj, ?_⟩
  rw [← directJet_eq (hA x hx q (lt_min_iff.mp hq).2),
      ← directJet_eq (hA x hx p (lt_min_iff.mp hp).2)]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hb

end CutOverlaps.History.Direct
