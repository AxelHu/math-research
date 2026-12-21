import TerminalDensity.Short

/-! A terminal estimate which retains all earlier input deficit. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

theorem profile_gap {A x : ℝ → ℝ} (ha : Profile A) (hx : Profile x) {b : ℝ}
    (h : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → x t ≤ A t)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    prim A u - prim x u ≤ prim A v - prim x v := by
  have he := diff_le hx ha huv
    (h.mono fun _ ht ht' => ht ⟨hu.trans_lt ht'.1, ht'.2.trans_le hv⟩)
  linarith

namespace ShortRow
variable {A G w : ℝ → ℝ} {b L ρ : ℝ} (r : ShortRow A G w b L ρ)
include r

theorem split (h : ∀ v ∈ Ioc 0 L, 0 < prim A v) :
    ρ * L ≤ prim G b - prim A b ∨
    ∃ u ∈ Icc 0 L, ρ * u ≤ prim G u - prim A u ∧ prim G b - prim G u = b - u := by
  obtain ⟨t, ht, hmax⟩ := (Row.out_compact (A := A) (G := G) (w := w) (b := b)).exists_isGreatest
    ⟨0, mem_insert _ _⟩
  rcases le_total L t with hlt | htl
  · left
    have ht' := r.long.out_range ht
    have hdom := profile_gap r.output r.input
      (r.long.dominates.mono fun _ he hz => he ⟨hz.1.le, hz.2.le⟩)
      ht'.1 ht'.2 le_rfl
    exact (r.carry h ht hlt).trans hdom
  · right
    obtain ⟨u, hu, hp, hg⟩ := r.front h
    have he := r.long.no_output r.length.le r.range le_rfl
      (fun z hz hzo => hz.1.not_ge ((show z ≤ t from hmax hzo).trans htl))
    exact ⟨u, hu, hp, by linarith⟩

theorem local_fill {x m : ℝ → ℝ} (h : ∀ v ∈ Ioc 0 L, 0 < prim A v)
    (hx : Profile x) (hm : Profile m)
    (hxa : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → x t ≤ A t)
    (hxm : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → x t ≤ 1 - m t)
    (hs : ∀ t ∈ Icc (b - L) b, ρ * (b - t) ≤ prim m b - prim m t) :
    prim A (b - L) - prim x (b - L) + ρ * L ≤ prim G b - prim x b := by
  have ha0 := sub_nonneg.mpr r.range
  have hab := sub_le_self b r.length.le
  rcases r.split h with hfull | ⟨u, hu, hp, hg⟩
  · linarith [profile_gap r.input hx hxa ha0 hab le_rfl]
  let v := max (b - L) u
  have hv : v ∈ Icc (b - L) b :=
    ⟨le_max_left _ _, max_le hab (hu.2.trans r.range)⟩
  have huv : u ≤ v := le_max_right _ _
  have hv0 := ha0.trans hv.1
  have hA : prim A v - prim A u ≤ v - u := by
    rw [r.input.diff]
    have hle : (∫ y in u..v, A y) ≤ ∫ _ in u..v, (1 : ℝ) :=
      intervalIntegral.integral_mono_on huv (r.input.ii _ _) intervalIntegrable_const
        (fun y _ => r.input.top y)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hle
  have hgm := profile_gap r.input hx hxa ha0 hv.1 hv.2
  have hx1 := diff_le hx hm.om hv.2 (hxm.mono fun _ he hz => he ⟨hv0.trans_lt hz.1, hz.2⟩)
  rw [hm.om_diff] at hx1
  have hvu : L ≤ u + (b - v) := by
    dsimp [v]
    rcases max_choice (b - L) u with he | he <;> rw [he] <;> linarith [hu.1, r.range]
  have hρ := mul_le_mul_of_nonneg_left hvu r.density.le
  linarith [hs v hv]

end ShortRow
end TerminalDensity
