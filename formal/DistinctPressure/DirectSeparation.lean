import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set Filter Metric
open scoped Topology

/-! A uniform finite set of detecting coordinates, with one radius valid
for every nearby parameter. -/

namespace DistinctPressure

theorem uniform_coordinate_separation {X P : Type*} [TopologicalSpace X]
    [NormedAddCommGroup P] (K : Set X) (hk : IsCompact K)
    (D : ℕ → X → P → ℝ)
    (hc : ∀ j x, x ∈ K → ContinuousAt (fun z : X × P => D j z.1 z.2) (x, 0))
    (hsep : ∀ x ∈ K, ∃ j, D j x 0 ≠ 0) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧ ∀ x ∈ K, ∃ j ≤ n, ∀ p : P,
      ‖p‖ < r → r ≤ ‖D j x p‖ := by
  let T := ℕ × {r : ℝ // 0 < r}
  letI : Nonempty T := ⟨0, 1, one_pos⟩
  let A (t : T) := {x | ∃ j ≤ t.1, ∀ p : P, ‖p‖ < t.2.val → t.2.val ≤ ‖D j x p‖}
  let U (t : T) := interior (A t)
  have hmono (t u : T) (hn : t.1 ≤ u.1) (hr : u.2.val ≤ t.2.val) : U t ⊆ U u := by
    apply interior_mono
    rintro x ⟨j, hj, h⟩
    exact ⟨j, hj.trans hn, fun p hp => hr.trans (h p (hp.trans_le hr))⟩
  have hd : Directed (· ⊆ ·) U := by
    intro t u
    refine ⟨(max t.1 u.1, ⟨min t.2.val u.2.val, lt_min t.2.property u.2.property⟩), ?_, ?_⟩
    · exact hmono _ _ (le_max_left _ _) (min_le_left _ _)
    · exact hmono _ _ (le_max_right _ _) (min_le_right _ _)
  have hcov : K ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨j, hj⟩ := hsep x hx
    obtain ⟨c, hc₀, hc₁⟩ := exists_between (norm_pos_iff.mpr hj)
    have hmem : {z : X × P | c < ‖D j z.1 z.2‖} ∈ 𝓝 (x, 0) :=
      (hc j x hx).norm (Ioi_mem_nhds hc₁)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hmem
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hv
    refine mem_iUnion.mpr ⟨(j, ⟨min c r, lt_min hc₀ hr⟩), ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset hu
    intro y hy
    refine ⟨j, le_rfl, fun p hp => (min_le_left c r).trans ?_⟩
    have hpv : p ∈ v := hsub (by simpa [mem_ball] using hp.trans_le (min_le_right c r))
    exact (show c < ‖D j y p‖ from huv (show (y,p) ∈ u ×ˢ v from ⟨hy, hpv⟩)).le
  obtain ⟨t, ht⟩ := hk.elim_directed_cover U (fun _ => isOpen_interior) hcov hd
  exact ⟨t.1, t.2.val, t.2.property, fun x hx => show x ∈ A t from interior_subset (ht hx)⟩

end DistinctPressure
