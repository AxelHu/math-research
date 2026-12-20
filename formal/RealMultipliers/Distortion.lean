import RealMultipliers.Uniform

/-! Uniform compact bounds for the logarithmic derivative of the derivative. -/
noncomputable section
open Filter Set Topology Function Metric
namespace RealMultipliers

def preSchwarzian (g : ℂ → ℂ) (x : ℂ) : ℂ := deriv (deriv g) x / deriv g x

variable {Ω : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}

theorem preSchwarzian_comp (ho : IsOpen Ω) (hf : AnalyticOnNhd ℂ f Ω)
    (hg : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω Ω) (hx : x ∈ Ω)
    (hnf : deriv f (g x) ≠ 0) (hng : deriv g x ≠ 0) :
    preSchwarzian (f ∘ g) x =
      preSchwarzian f (g x) * deriv g x + preSchwarzian g x := by
  have he : deriv (f ∘ g) =ᶠ[𝓝 x] (deriv f ∘ g) * deriv g := by
    filter_upwards [ho.eventually_mem hx] with z hz
    exact ((hf _ (hm hz)).differentiableAt.hasDerivAt.comp z
      (hg _ hz).differentiableAt.hasDerivAt).deriv
  have h1 := (hf _ (hm hx)).deriv.differentiableAt.hasDerivAt.comp x
    (hg _ hx).differentiableAt.hasDerivAt
  have h2 := (hg _ hx).deriv.differentiableAt.hasDerivAt
  unfold preSchwarzian
  rw [he.deriv_eq, (h1.mul h2).deriv, he.self_of_nhds, Pi.mul_apply, comp_apply]
  field_simp

namespace Family
variable {ι : Type*} {φ : ι → ℂ → ℂ} (F : Family Ω φ)
include F

theorem generator_bound [Finite ι] {K : Set ℂ} (hc : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ z ∈ K, ‖preSchwarzian (φ i) z‖ ≤ M := by
  have h : ∀ i, ContinuousOn (preSchwarzian (φ i)) K := by
    intro i
    have A := F.letter i
    exact (A.hol.deriv.deriv.continuousOn.mono hsub).div
      (A.hol.deriv.continuousOn.mono hsub) fun _ hz =>
        no_critical F.domain.op A.hol A.inj (hsub hz)
  choose M hM using fun i => hc.exists_bound_of_continuousOn (h i)
  obtain ⟨B, hB⟩ := (Set.finite_range M).bddAbove
  refine ⟨|B| + 1, by positivity, fun i z hz => ?_⟩
  exact (hM i z hz).trans ((hB (mem_range_self i)).trans
    ((le_abs_self _).trans (lt_add_one _).le))

theorem distortion [Finite ι] {K : Set ℂ} (hc : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : List ι, ∀ z ∈ K, ‖preSchwarzian (word φ w) z‖ ≤ C := by
  obtain ⟨q, hq, hq1, _, he⟩ := F.uniform_decay
  obtain ⟨B, hB, hbound⟩ := he K hsub hc
  obtain ⟨M, hM, hgen⟩ := F.generator_bound (hc.union F.core_compact)
    (union_subset hsub F.core_subset)
  have hstep : ∀ w : List ι, ∀ z ∈ K,
      ‖preSchwarzian (word φ w) z‖ ≤ M * B * ∑ j ∈ Finset.range w.length, q ^ j := by
    intro w
    induction w with
    | nil =>
      intro z _
      simp [word, preSchwarzian, deriv_id]
    | cons i w ih =>
      intro z hz
      have hwK : word φ w z ∈ K ∪ core Ω φ := by
        by_cases hw : w = []
        · subst w; exact Or.inl hz
        · exact Or.inr (F.maps_core ⟨w, hw, rfl⟩ (hsub hz))
      have A := F.letter i
      have hne := no_critical F.domain.op A.hol A.inj (F.maps w (hsub hz))
      rw [word, preSchwarzian_comp F.domain.op A.hol (F.hol w) (F.maps w) (hsub hz)
        hne (F.word_regular w (hsub hz)), List.length_cons, Finset.sum_range_succ,
        mul_add, add_comm (M * B * _), mul_assoc M B]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (mul_le_mul (hgen i _ hwK) (hbound w z hz)
        (norm_nonneg _) hM.le) (ih z hz)
  refine ⟨M * B * (1 - q)⁻¹, by have := sub_pos.mpr hq1; positivity, fun w z hz => ?_⟩
  apply (hstep w z hz).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← tsum_geometric_of_lt_one hq.le hq1]
  exact (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _
    (fun _ _ => by positivity)

end Family
end RealMultipliers
