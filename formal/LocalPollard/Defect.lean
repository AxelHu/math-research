import LocalPollard.Dense
import LocalPollard.Split

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α b δ z : ℝ} {n : ℕ}

/-- A positive trial deficit forces some intermediate overlap. The
two sides have different constants near test densities zero and one. -/
theorem GapAt.shift (g : GapAt P Q T b δ z)
    (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 < α) (ha' : α ≤ 1) (ht : Tested T h α)
    (hb : b ≤ α*(1-h)) (hδ : 0 < δ) :
    ∃ t : ℝ, |t| ≤ h ∧ (1-α)*δ ≤ cross P Q t ∧ cross P Q t ≤ mass P - α*δ := by
  have hb' : b ≤ α := by linarith [mul_pos ha hh]
  obtain ⟨_,_,hbase,_⟩ := g.positive hp hq hr hδ (hb'.trans ha')
  obtain ⟨u,hu,hu'⟩ := gap_forces_missing hp hq hr hh he hin ha ha' ht hb hδ g
  rcases le_total ((1-α)*δ) (cross P Q u) with hok | hlo
  · exact ⟨u,hu,hok,hu'⟩
  obtain ⟨v,hv,hv'⟩ := gap_forces_intersection hp hq hr hh he ha' ht hb' hδ g
  obtain ⟨t, ht', heq⟩ := isPreconnected_Icc.intermediate_value
    (show u ∈ Icc (-h) h from abs_le.mp hu) (abs_le.mp hv)
    (continuous_cross hp hq).continuousOn (show (1-α)*δ ∈ Icc _ _ from ⟨hlo,hv'⟩)
  exact ⟨t,abs_le.mpr ht',heq.ge,by linarith only [heq,hbase]⟩

theorem GapAt.first (g : GapAt P Q T b δ z)
    (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0) {t : ℝ}
    (ht : |t| ≤ h) (hz : z ≤ cross P Q t) :
    GapAt (meet P Q t) (join P Q t) T b δ z := by
  obtain ⟨_,_,_,hu,hv,hs,hc⟩ := inner_transform hp hq hr hin ht
  refine ⟨g.nonneg,hz.trans_eq hu.symm,g.right.trans hv,g.level,?_⟩
  rw [trial, ← hs]
  exact (add_le_add hc le_rfl).trans g.gap

/-- A small intersection may cost less than the target. Subtract
its exact contribution to the same quadratic, and charge the rest
to the pair of residual functions. -/
theorem GapAt.second (g : GapAt P Q T b δ z)
    (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hT : Tested T h α) (hb : b ≤ α) {t : ℝ}
    (ht : |t| ≤ h) (hz : cross P Q t ≤ z) :
    GapAt (rest P Q t) (rest Q P (-t)) T b δ (z-cross P Q t) := by
  obtain ⟨hu,hv,_,hu',_,hs,_⟩ := inner_transform hp hq hr hin ht
  have hnn : 0 ≤ cross P Q t := hu.mass_nn.trans_eq hu'
  refine ⟨sub_nonneg.mpr hz,?_,?_,(sub_le_self z hnn).trans g.level,?_⟩
  · rw [rest_mass hp hq]
    exact sub_le_sub g.left le_rfl
  · rw [rest_mass hq hp, cross_flip hp hq]
    exact sub_le_sub g.right le_rfl
  rw [rest_mass hp hq, rest_mass hq hp, cross_flip hp hq]
  have hsplit := g.gap
  rw [split_identity hp hq hr hin ht, trial_split _ _ _ _ (cross P Q t)] at hsplit
  have hm : cross P Q t * (mass P + mass Q + b - 1 - cross P Q t) ≤
      triple (meet P Q t) (join P Q t) T := by
    refine le_trans ?_ (cost_unit hu hv hr hh he hT)
    rw [hu']
    apply mul_le_mul_of_nonneg_left _ hnn
    linarith only [hs,hu',hb]
  linarith only [hsplit,hm]

theorem GapAt.step (g : GapAt P Q T b δ z)
    (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 < α) (ha' : α ≤ 1) (ht : Tested T h α)
    (hb : b ≤ α*(1-h)) (hδ : 0 < δ) :
    ∃ P' Q' z', Band P' ∧ Band Q' ∧ (∀ x ∉ Icc h (1-h), P' x = 0) ∧
      GapAt P' Q' T b δ z' ∧ mass P' + min α (1-α)*δ ≤ mass P := by
  obtain ⟨t,ht',hlo,hhi⟩ := g.shift hp hq hr hh he hin ha ha' ht hb hδ
  rcases le_total z (cross P Q t) with h | h
  · obtain ⟨hu,hv,hs,hu',_⟩ := inner_transform hp hq hr hin ht'
    refine ⟨_,_,_,hu,hv,hs,g.first hp hq hr hin ht' h,?_⟩
    linarith only [hu',hhi,mul_le_mul_of_nonneg_right (min_le_left α (1-α)) hδ.le]
  refine ⟨_,_,_,rest_band hp hq t,rest_band hq hp (-t),?_,
    g.second hp hq hr hh he hin ht (by linarith [mul_pos ha hh]) ht' h,?_⟩
  · intro x hx
    simp only [rest,hin x hx,zero_mul]
  rw [rest_mass hp hq]
  linarith only [hlo,mul_le_mul_of_nonneg_right (min_le_right α (1-α)) hδ.le]

end LocalPollard
