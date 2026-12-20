import HolomorphicOverlaps.PlaneBudget

/-!
# The depth chosen from the restricted supremum

No special growth condition is imposed on the original sequence,
beyond the logarithmic separation failure in FastOn.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ : ℂ} {r M σ d C : ℝ} {v : Bool → List ι}
  {p q : ℕ → List ι} {u : ℕ → ℝ}

theorem Selection.marked (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hk : Anchor Ω K φ) (hM : 1 ≤ M) (hb : Ω ⊆ closedBall 0 M)
    (hf : FastOn φ p q K C u) :
    ∃ (a : ℝ) (m : ℕ → ℕ), 0 < a ∧ a < 1 ∧ Tendsto m atTop atTop ∧
      ∀ᶠ j in atTop, Marked (patch K r) (gap φ M (p j) (q j)) r σ d a
        (p j).length (m j) := by
  obtain ⟨x, hx⟩ := s.observed h hk hM hb hf
  let t := observation (fun j => gap φ M (p j) (q j)) x
  obtain ⟨c, hc⟩ := exists_nat_gt (1 + 8 * d / r)
  have hd := s.separated.distinct
  have hr := s.radius
  have hc' : 0 < c := by
    exact_mod_cast lt_trans (by positivity : 0 < 1 + 8 * d / r) hc
  obtain ⟨a, ha, ha', he⟩ := half_root (show 0 < 2 * c by positivity)
  have ht : Tendsto (fun j => height (t j)) atTop atTop :=
    height_tendsto hx.tends (hx.maximum.mono fun _ hj => hj.2.1)
  have hn : Tendsto (fun j => c * height (t j)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hc') ht
  have hσ := s.separated.positive
  refine ⟨a, fun j => depth (c * height (t j)), ha, ha', depth_tendsto.comp hn, ?_⟩
  filter_upwards [hx.maximum, ht.eventually (eventually_ge_atTop 64),
    observed_fast hM hf hx (by positivity : 0 < σ ^ 2),
    observed_fast hM hf hx (by norm_num : 0 < (1 / 2 : ℝ))] with j hj h₁ h₂ h₃
  exact mark (s.disk h hM hb _ _) (mem_closedBall_zero_iff.mp hj.1.2) hj.2.1 hj.2.2
    hc.le hc' ha ha' he hσ h₁ h₂ h₃

end HolomorphicOverlaps
