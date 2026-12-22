import CutOverlaps.PairGeometry
import CutOverlaps.PairSlopes

/-! An explicit orbit for testing an analytic coboundary. The
attractor need never be chosen or equipped with a measure. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Swap
open TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ}
    {i : A} {c x : ℝ} {ψ : ℝ → ℝ}
    (d : Distortion.Data f segment)

theorem approaches (hc : c ∈ segment) (fixed : f i c = c)
    (hx : x ∈ segment) (n : ℕ) : dist ((f i)^[n] x) c ≤ d.ρ ^ n := by
  have h := contracts d (fun _ : Fin n => i) hx hc
  rw [product_repeat,Function.iterate_fixed fixed] at h
  have unit : dist x c ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩
  exact h.trans (mul_le_of_le_one_right (pow_nonneg d.small.1.le _) unit)

include d in
theorem converges (hc : c ∈ segment) (fixed : f i c = c)
    (hx : x ∈ segment) : Tendsto (fun n : ℕ => (f i)^[n] x) atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one d.small.1.le d.small.2)
    (fun _ => dist_nonneg) (approaches d hc fixed hx)

theorem punctured (s : Interval f) (hc : c ∈ segment) (fixed : f i c = c)
    (hx : x ∈ segment) (ne : x ≠ c) (n : ℕ) : (f i)^[n] x ≠ c := by
  have good := regular s (fun _ : Fin n => i)
  rw [product_repeat] at good
  obtain ⟨lo,_,pos,_,bounds⟩ := good.bounds
  have lower := (bounds x hx c hc).1
  rw [Function.iterate_fixed fixed] at lower
  exact dist_pos.mp ((mul_pos pos (dist_pos.mpr ne)).trans_le lower)

def delta (ψ g : ℝ → ℝ) (x : ℝ) := ψ x - ψ (g x)

omit [Nonempty A] in
theorem analytic_delta (smooth : AnalyticOnNhd ℝ ψ segment) (s : Interval f) (i : A) :
    AnalyticOnNhd ℝ (delta ψ (f i)) segment :=
  smooth.sub (smooth.comp (s.analytic i) (s.forward i))

include d in
theorem constant_of_invariant (hc : c ∈ segment) (fixed : f i c = c)
    (smooth : AnalyticOnNhd ℝ ψ segment) (same : ∀ t ∈ segment, ψ t = ψ (f i t)) :
    ∀ t ∈ segment, ψ t = ψ c := by
  intro t ht
  have e (n : ℕ) : ψ ((f i)^[n] t) = ψ t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',←same _ ((d.forward i).iterate n ht),ih]
  have lim : Tendsto (fun n : ℕ => ψ ((f i)^[n] t)) atTop (𝓝 (ψ c)) :=
    (smooth c hc).continuousAt.tendsto.comp (converges d hc fixed ht)
  simp only [e] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

include d in
theorem orbit_hit (s : Interval f) (hc : c ∈ segment) (fixed : f i c = c)
    (hx : x ∈ segment) (ne : x ≠ c)
    (smooth : AnalyticOnNhd ℝ ψ segment) (varies : ¬ ∀ t ∈ segment, ψ t = ψ c) :
    ∃ n : ℕ, deriv (delta ψ (f i)) ((f i)^[n] x) ≠ 0 := by
  by_contra! miss
  have tend : Tendsto (fun n : ℕ => (f i)^[n] x) atTop (𝓝[≠] c) :=
    tendsto_nhdsWithin_iff.mpr ⟨converges d hc fixed hx,
      Eventually.of_forall (fun n => punctured s hc fixed hx ne n)⟩
  have many : ∃ᶠ t in 𝓝[≠] c, deriv (delta ψ (f i)) t = 0 := by
    intro avoid
    obtain ⟨n,hn⟩ := (tend.eventually avoid).exists
    exact hn (miss n)
  have an := analytic_delta smooth s i
  have zero := an.deriv.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0:ℝ))) (convex_Icc _ _).isPreconnected hc many
  apply varies
  apply constant_of_invariant d hc fixed smooth
  intro t ht
  have diff := constant_of_zero an (fun _ h => zero h) ht hc
  rw [delta,delta,fixed,sub_self] at diff
  exact sub_eq_zero.mp diff

end CutOverlaps.Line.Swap
