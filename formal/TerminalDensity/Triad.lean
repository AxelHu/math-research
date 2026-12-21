import TerminalDensity.Used

/-! Reflection at all support points of the centre law,
and the dual assertion at the first occurrence of a rank. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

structure Triad (A B m : ℝ → ℝ) : Prop where
  input : Profile A
  output : Profile B
  active : Profile m
  add : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
    0 < z.1 → z.1 < z.2 → 0 < A z.1 → 0 < m z.2 →
      min 1 (A z.1 + m z.2) ≤ B (2*z.2-z.1)

theorem sections_rev {P : ℝ → ℝ → Prop}
    (h : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), P z.1 z.2) :
    ∀ᵐ u : ℝ, ∀ᵐ t : ℝ, P t u := by
  have hm : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume).map Prod.swap, P z.1 z.2 := by
    rw [Measure.prod_swap]
    exact h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hm)

namespace Triad
variable {A B m : ℝ → ℝ} (r : Triad A B m)
include r

theorem centre_diff {u l v : ℝ} (hu : u ∈ used m)
    (hl : 0 ≤ l) (hlv : l ≤ v) (hv : v < u) :
    prim A v - prim A l ≤ prim B (2*u-l) - prim B (2*u-v) := by
  let C := {x : ℝ | x ≤ v ∨ prim A v - prim A l ≤ prim B (2*x-l) - prim B (2*x-v)}
  have hc : IsClosed C := isClosed_Iic.union (isClosed_le continuous_const
    ((r.output.cont.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
      (r.output.cont.comp ((continuous_const.mul continuous_id).sub continuous_const))))
  suffices used m ⊆ C from (this hu).resolve_left hv.not_ge
  apply r.active.used_of_ae hc
  have rows : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, 0 < t → t < x → 0 < A t → 0 < m x →
      min 1 (A t + m x) ≤ B (2*x-t) :=
    sections_rev r.add
  filter_upwards [rows] with x hx
  intro _ hm
  rcases le_or_gt x v with h | h
  · exact Or.inl h
  right
  rw [← r.output.reflect_diff x l v]
  apply diff_le r.input (r.output.reflect x) hlv
  filter_upwards [hx] with t ht
  intro ht'
  by_cases hp : 0 < A t
  · exact le_trans (le_min (r.input.top t) (le_add_of_nonneg_right hm.le))
      (ht (hl.trans_lt ht'.1) (ht'.2.trans h) hp hm)
  · exact (le_of_not_gt hp).trans (r.output.nn _)

theorem centre {u : ℝ} (hu : u ∈ used m) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 u → A t ≤ B (2*u-t) := by
  apply ae_of_differences r.input (r.output.reflect u) le_rfl (r.active.used_nn hu)
  intro l v hl hlv hv
  rw [r.output.reflect_diff]
  exact r.centre_diff hu hl.le hlv.le hv

theorem from_start_diff {t l v : ℝ} (ht : t ∈ used A)
    (hl : t < l) (hlv : l ≤ v) :
    prim m v - prim m l ≤ (prim (fun x => B (2*x-t)) v -
      prim (fun x => B (2*x-t)) l) := by
  let C := {y : ℝ | l ≤ y ∨ prim m v - prim m l ≤
    prim (fun x => B (2*x-y)) v - prim (fun x => B (2*x-y)) l}
  have hc : IsClosed C :=
    isClosed_Ici.union (isClosed_le continuous_const (r.output.affine_cont l v))
  suffices used A ⊆ C from (this ht).resolve_left hl.not_ge
  apply r.input.used_of_ae hc
  filter_upwards [Measure.ae_ae_of_ae_prod r.add] with y hy
  intro hp ha
  rcases le_or_gt l y with h | h
  · exact Or.inl h
  right
  apply diff_le r.active (r.output.affine y) hlv
  filter_upwards [hy] with x hx
  intro hx'
  by_cases hm : 0 < m x
  · exact le_trans (le_min (r.active.top x) (le_add_of_nonneg_left ha.le))
      (hx hp (h.trans hx'.1) ha hm)
  · exact (le_of_not_gt hm).trans (r.output.nn _)

theorem from_start {t : ℝ} (ht : t ∈ used A) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ u : ℝ, u ∈ Ioo t b → m u ≤ B (2*u-t) := by
  apply ae_of_differences r.active (r.output.affine t) (r.input.used_nn ht) hb
  exact fun _ _ h₁ h₂ _ => r.from_start_diff ht h₁ h₂.le

end Triad
end TerminalDensity
