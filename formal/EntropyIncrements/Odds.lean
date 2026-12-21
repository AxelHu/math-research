import EntropyIncrements.Profile
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odds and a continuous maximum over a compact interval
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

def odds (y : ℝ) := y / (1-y)

theorem odds_nonneg {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) : 0 ≤ odds y :=
  div_nonneg hy.1 (sub_nonneg.mpr hy.2.le)

theorem odds_tangent {y : ℝ} (hy : y < 1) (x : ℝ) :
    y ≤ x^2 * odds y + (1-x)^2 := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hy)
  unfold odds
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')]
  linarith only [sq_nonneg (y-(1-x))]

theorem odds_inverse {x : ℝ} (hx : 0 ≤ x) :
    x/(1+x) ∈ Set.Ico (0:ℝ) 1 ∧ odds (x/(1+x)) = x := by
  have hd : 0 < 1+x := by positivity
  refine ⟨⟨div_nonneg hx hd.le,(div_lt_iff₀ hd).mpr (by linarith only)⟩,?_⟩
  have hii : 1-x/(1+x) = 1/(1+x) := by field_simp; ring
  unfold odds
  rw [hii]
  field_simp

/-- A choice of maximizers gives a continuous value function even when
the choice itself has no regularity. -/
theorem compact_maximum {h : ℝ} (hh : 0 ≤ h) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    ∃ m : C(ℝ,ℝ), ∀ t, (∃ u ∈ Set.Icc 0 h, m t = f (t,u)) ∧
      ∀ u ∈ Set.Icc 0 h, f (t,u) ≤ m t := by
  have ex (t : ℝ) := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hh)
    (show ContinuousOn (fun u => f (t,u)) _ from
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
  choose s hs hm using ex
  let g (t : ℝ) := f (t,s t)
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t => tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      have hl : Continuous (fun z => f (z,s t)) :=
        hf.comp (continuous_id.prodMk continuous_const)
      filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hb)] with z hz
      exact lt_of_lt_of_le hz (hm z (hs t))
    · intro b hb
      have inc : ({t} : Set ℝ) ×ˢ Set.Icc 0 h ⊆ {z | f z < b} := by
        rintro ⟨z,u⟩ ⟨hz,hu⟩
        change z = t at hz
        subst z
        exact lt_of_le_of_lt (hm t hu) hb
      obtain ⟨U,V,ho,_,ht,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton
        isCompact_Icc (isOpen_lt hf continuous_const) inc
      filter_upwards [ho.eventually_mem (ht (Set.mem_singleton t))] with z hz
      exact hUV (Set.mk_mem_prod hz (hv (hs z)))
  exact ⟨⟨g,hc⟩,fun t => ⟨⟨s t,hs t,rfl⟩,fun _ hu => hm t hu⟩⟩

end EntropyIncrements
