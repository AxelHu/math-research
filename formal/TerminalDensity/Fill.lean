import TerminalDensity.Charge

/-! Terminal filling from a two-variable addition inequality. No
assumption on the number of components of either support is needed. -/

open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace TerminalDensity

def budget (A G : ℝ → ℝ) (ρ t : ℝ) : ℝ := prim G t - prim A t - ρ * t

@[simp] theorem budget_zero (A G : ℝ → ℝ) (ρ : ℝ) : budget A G ρ 0 = 0 := by
  simp [budget]

namespace Row
variable {A G w : ℝ → ℝ} {b ρ : ℝ} (r : Row A G w b ρ)
include r

theorem lip : LipschitzWith (1 + 1 + ‖ρ‖₊) (budget A G ρ) := by
  have hm : LipschitzWith ‖ρ‖₊ (fun t : ℝ => ρ * t) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs]
  exact (r.output.lip.sub r.input.lip).sub hm

theorem joints : ∀ᵐ t : ℝ, t ∈ outgoing A G w b → t ∈ incoming A G w b →
    ∃ d, HasDerivAt (budget A G ρ) d t ∧ 0 ≤ d := by
  filter_upwards [r.joint, r.output.deriv r.positive.le, r.input.deriv r.positive.le]
    with t hj hg ha
  intro ho hi
  have ht := r.out_range ho
  exact ⟨G t - A t - ρ * 1, ((hg ht).sub (ha ht)).sub ((hasDerivAt_id' t).const_mul ρ),
    by simpa only [mul_one] using sub_nonneg.mpr (hj ho hi)⟩

theorem core (h : ∀ v ∈ Ioc 0 b, 0 < prim A v) {t : ℝ} (ht : t ∈ outgoing A G w b) :
    ρ * t ≤ prim G t - prim A t := by
  have hB : Backward (budget A G ρ) (outgoing A G w b) (incoming A G w b) := by
    apply of_blocks out_compact in_compact (mem_insert _ _) (r.in_zero h)
    intro a l y u hblock
    unfold budget
    linarith [r.block_paid hblock]
  have hz := crossing r.lip out_compact (fun _ hc => (r.out_range hc).1) hB r.joints ht
  rw [budget_zero] at hz
  exact sub_nonneg.mp hz

theorem fill {x m : ℝ → ℝ} (h : ∀ v ∈ Ioc 0 b, 0 < prim A v)
    (hx : Profile x) (hm : Profile m)
    (hxa : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → x t ≤ A t)
    (hxm : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → x t ≤ 1 - m t)
    (hs : ∀ t ∈ Icc 0 b, ρ * (b - t) ≤ prim m b - prim m t) :
    ρ * b ≤ prim G b - prim x b := by
  obtain ⟨t, ht, hmax⟩ := (out_compact (A := A) (G := G) (w := w) (b := b)).exists_isGreatest
    ⟨0, mem_insert _ _⟩
  have ht' := r.out_range ht
  have hp := r.core h ht
  have h0 := r.no_output ht'.1 ht'.2 le_rfl
    (fun z hz hzo => hz.1.not_ge (hmax hzo))
  have h1 := diff_le hx r.input ht'.1
    (hxa.mono fun _ hz hzt => hz ⟨hzt.1, hzt.2.trans_le ht'.2⟩)
  have h2 := diff_le hx hm.om ht'.2
    (hxm.mono fun _ hz hzt => hz ⟨ht'.1.trans_lt hzt.1, hzt.2⟩)
  rw [prim_zero, prim_zero] at h1
  rw [hm.om_diff] at h2
  linarith [hs t ht']

theorem weak {x : ℝ → ℝ} (hx : Profile x)
    (hxa : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → x t ≤ A t) :
    0 ≤ prim G b - prim x b := by
  have h := diff_le hx r.output r.positive.le (by
    filter_upwards [hxa, r.dominates] with t h1 h2
    exact fun ht => (h1 ht).trans (h2 ⟨ht.1.le, ht.2.le⟩))
  simpa only [prim_zero, sub_zero] using sub_nonneg.mpr h

end Row
end TerminalDensity
