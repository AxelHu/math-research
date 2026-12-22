import CutOverlaps.PairOrbit
import CutOverlaps.PairOscillation

/-! A fixed inner word can place the full interval inside a
regularity neighborhood. The chosen fixed point may be 0 or 1. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Swap
open TestGeometry

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ}
    {i : A} {c : ℝ} {ψ : ℝ → ℝ}
    (s : Interval f) (d : Distortion.Data f segment)

include s d in
theorem regular_word {m : ℕ} (hc : c ∈ segment) (fixed : f i c = c)
    (smooth : AnalyticOnNhd ℝ ψ segment) (u : Word A m)
    (live : deriv ψ (product f u c) ≠ 0) :
    ∃ b : ℕ, ∃ t : Word A b, Regular (ψ ∘ product f t) := by
  have open_set := (smooth.deriv _ (forward s u hc)).continuousAt.eventually_ne live
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp open_set
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one pos d.small.2
  let v : Word A k := fun _ => i
  let t : Word A (m+k) := Fin.append u v
  have eq : product f t = product f u ∘ (f i)^[k] := by
    unfold t v
    rw [product_append,product_repeat]
  have near (x : ℝ) (hx : x ∈ segment) : dist (product f t x) (product f u c) < ε := by
    rw [eq,Function.comp_apply]
    have hv := (s.forward i).iterate k hx
    exact ((shrinks d u hv hc).trans (approaches d hc fixed hx k)).trans_lt hk
  refine ⟨_,t,smooth.comp (regular s t).smooth (forward s t),?_⟩
  intro x hx
  rw [deriv_comp x (smooth _ (forward s t hx)).differentiableAt ((regular s t).diff hx)]
  exact mul_ne_zero (sub (Metric.mem_ball.mpr (near x hx))) ((regular s t).nz _ hx)

include s d in
theorem localize (hc : c ∈ segment) (fixed : f i c = c)
    (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (smooth : AnalyticOnNhd ℝ ψ segment) (varies : ¬ ∀ t ∈ segment, ψ t = ψ c) :
    ∃ b : ℕ, ∃ t : Word A b, Regular (delta ψ (f i) ∘ product f t) := by
  obtain ⟨v,hv⟩ := not_forall.mp (show ¬ ∀ a, f a c = c from fun h => moves ⟨c,hc,h⟩)
  obtain ⟨n,hn⟩ := orbit_hit d s hc fixed (s.forward v hc) hv smooth varies
  let u : Word A (n+1) := Fin.append (fun _ : Fin n => i) (fun _ : Fin 1 => v)
  apply regular_word s d hc fixed (analytic_delta smooth s i) u
  rwa [show product f u = (f i)^[n] ∘ f v by
    unfold u
    rw [product_append,product_one,product_repeat],Function.comp_apply]

end CutOverlaps.Line.Swap
