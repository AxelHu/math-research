import SliceOscillations.Averages.SampleLimit

/-! Pointwise equidistribution of all inverse branch coordinates.
First handle a single positive-length interval on its own full set. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Offsets

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open OffsetCount Displaced Projection

def density (v : Circle) (y : ℝ) := ((sigma v).rnDeriv volume y).toReal

theorem fixed (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ θ ∂angles, ∀ᵐ y ∂volume, Tendsto (OffsetCount.mass (Circle.exp θ) y a t)
      atTop (𝓝 (2*t*density (Circle.exp θ) y)) := by
  have all : ∀ᵐ θ ∂angles, ∀ k : ℕ, ∀ᵐ y ∂volume, ∀ s ∈ ({t-r k,t+r k} : Set ℝ), 0 < s →
      Tendsto (sample (Circle.exp θ) y a s k) atTop (𝓝 (2*s*density (Circle.exp θ) y)) := by
    refine ae_all_iff.mpr fun k => ?_
    have get (s : ℝ) : ∀ᵐ θ ∂angles, ∀ᵐ y ∂volume, 0 < s →
        Tendsto (sample (Circle.exp θ) y a s k) atTop
          (𝓝 (2*s*density (Circle.exp θ) y)) := by
      by_cases h : 0 < s
      · filter_upwards [SampleLimit.limit a h k] with θ e
        filter_upwards [e] with y hy using fun _ => hy
      exact ae_of_all _ fun _ => ae_of_all _ fun _ hs => (h hs).elim
    filter_upwards [get (t-r k),get (t+r k)] with θ u v
    filter_upwards [u,v] with y p q s h
    rcases Set.mem_insert_iff.mp h with e|e
    · subst s; exact p
    rw [Set.mem_singleton_iff] at e
    subst s; exact q
  filter_upwards [all] with θ h
  filter_upwards [ae_all_iff.mpr h] with y good
  let f := density (Circle.exp θ) y
  have z : Tendsto r atTop (𝓝 0) := shrinks.mono_right nhdsWithin_le_nhds
  have l : Tendsto (fun k => 2*(t-r k)*f) atTop (𝓝 (2*t*f)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := t) |>.sub z).const_mul 2).mul_const f
  have u : Tendsto (fun k => 2*(t+r k)*f) atTop (𝓝 (2*t*f)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := t) |>.add z).const_mul 2).mul_const f
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨k,hk,p⟩ := ((l.eventually (lt_mem_nhds hb)).and (z.eventually (gt_mem_nhds ht))).exists
    have a := good k (t-r k) (by simp) (sub_pos.mpr p)
    filter_upwards [a.eventually (lt_mem_nhds hk)] with n hn using
      lt_of_lt_of_le hn (OffsetCount.left _ _ _ _ _ _)
  obtain ⟨k,hk⟩ := (u.eventually (gt_mem_nhds hb)).exists
  have p : 0 < r k := mul_pos (by norm_num) (rad_pos k)
  have a := good k (t+r k) (by simp) (add_pos ht p)
  filter_upwards [a.eventually (gt_mem_nhds hk)] with n hn using
    lt_of_le_of_lt (OffsetCount.right _ _ _ _ _ _) hn

def interval (v : Circle) (y l u : ℝ) :=
  OffsetCount.mass v y ((l+u)/2) ((u-l)/2)

theorem selected_iff {v : Circle} {y l u : ℝ} {n : ℕ} {w : Word n} :
    w ∈ selected v y ((l+u)/2) ((u-l)/2) n ↔ address v y w ∈ Icc l u := by
  rw [criterion,show (l+u)/2 - (u-l)/2 = l by ring,show (l+u)/2 + (u-l)/2 = u by ring]

theorem mono {l u l' u' : ℝ} (h : l' ≤ l) (k : u ≤ u') (v : Circle) (y : ℝ) (n : ℕ) :
    interval v y l u n ≤ interval v y l' u' n := by
  unfold interval OffsetCount.mass
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro w hw
  exact selected_iff.mpr (Icc_subset_Icc h k (selected_iff.mp hw))

theorem rational :
    ∀ᵐ θ ∂angles, ∀ᵐ y ∂volume, ∀ l u : ℚ, l < u →
      Tendsto (interval (Circle.exp θ) y l u) atTop
        (𝓝 (((u:ℝ)-l)*density (Circle.exp θ) y)) := by
  have e (l u : ℚ) : ∀ᵐ θ ∂angles, ∀ᵐ y ∂volume, l < u →
      Tendsto (interval (Circle.exp θ) y l u) atTop
        (𝓝 (((u:ℝ)-l)*density (Circle.exp θ) y)) := by
    by_cases h : l < u
    · have a : (l:ℝ) < u := by exact_mod_cast h
      filter_upwards [fixed (((l:ℝ)+u)/2)
        (by linarith : 0 < ((u:ℝ)-l)/2)] with θ ht
      filter_upwards [ht] with y hy _
      rwa [show 2*(((u:ℝ)-l)/2) = u-l by ring] at hy
    exact ae_of_all _ fun _ => ae_of_all _ fun _ hs => (h hs).elim
  have a := ae_all_iff.mpr fun l => ae_all_iff.mpr (e l)
  filter_upwards [a] with θ h
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr (h l)

end SliceOscillations.Averages.Offsets
