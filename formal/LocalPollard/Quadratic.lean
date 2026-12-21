import LocalPollard.Large
import LocalPollard.Small

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

variable {η c : ℝ}

theorem quadratic_shift (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α)
    (hη : h ≤ η) (ha : 3*η/2 ≤ α) (hd : 0 < 1-α)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hP : η/2 ≤ mass P) (hQ : 2*η ≤ mass Q)
    (hs : 1-α+5*η/2 ≤ mass P + mass Q) (hj : triple P Q T ≤ η^2/2) :
    ∃ t : ℝ, |t| ≤ h ∧ η/2 ≤ cross P Q t ∧ cross P Q t ≤ mass P - η^2/4 := by
  have hη' : 0 < η := hh.trans_le hη
  have hP' : 2*η < mass P := by
    by_contra! hsmall
    have hbound := (cost_unit hp hq hr hh he ht).trans hj
    linarith only [hbound,mul_le_mul_of_nonneg_left hs hp.mass_nn,
      mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hsmall),sq_pos_of_pos hη']
  have hunit : 2*h ≤ 1 := by linarith [hp.mass_le]
  have hh' : h ≤ 1/4 := by
    linarith only [interior_width hp hunit hin,hP',hη]
  obtain ⟨t,ht',ht''⟩ := small_cross hp hq hr hh he ht hh' hη' ha hP' hs hj
  rcases le_total (η/2) (cross P Q t) with hu | hu
  · exact ⟨t,ht',hu,ht''⟩
  obtain ⟨s,hs',hs''⟩ := large_cross hp hq hr hh he ht hd hη' hin hP' hQ hs hj
  obtain ⟨u,hu',heq⟩ := isPreconnected_Icc.intermediate_value
    (show t ∈ Icc (-h) h from abs_le.mp ht') (abs_le.mp hs')
    (continuous_cross hp hq).continuousOn (show η/2 ∈ Icc _ _ from ⟨hu,hs''⟩)
  exact ⟨u, abs_le.mpr hu',heq.ge,by
    linarith only [heq,hP',hη',mul_le_mul_of_nonneg_left
      (show η ≤ 1 by linarith) hη'.le]⟩

/-- The mass decrement and all thresholds are independent of the mesh
once the mesh is no larger than the density margin. -/
theorem quadratic_iteration (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α)
    (hη : h ≤ η) (ha : 3*η/2 ≤ α) (hd : 0 < 1-α)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hP : η/2 ≤ mass P) (hQ : 2*η ≤ mass Q)
    (hs : 1-α+5*η/2 ≤ mass P + mass Q) (hj : triple P Q T ≤ η^2/2)
    (m : ℕ) : (m : ℝ)*(η^2/4) ≤ mass P := by
  induction m generalizing P Q with
  | zero => simpa only [Nat.cast_zero, zero_mul] using hp.mass_nn
  | succ m ih =>
    obtain ⟨t, hsmall, hlo, hhi⟩ :=
      quadratic_shift hp hq hr hh he ht hη ha hd hin hP hQ hs hj
    obtain ⟨hm,hj',hin',hmass,hjoin,hsum,hnew⟩ :=
      inner_transform hp hq hr hin hsmall
    have hi := ih hm hj' hin' (hlo.trans_eq hmass.symm) (hQ.trans hjoin)
      (hs.trans_eq hsum) (hnew.trans hj)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hi,hhi,hmass]

theorem quadratic_scale (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hη : h ≤ η)
    (ha : 3*η/2 ≤ α) (hd : 0 < 1-α) (ht : Tested T h α)
    (hP : η/2 + 2*h ≤ mass P) (hQ : 2*η ≤ mass Q)
    (hs : 1-α+5*η/2+2*h ≤ mass P + mass Q) :
    η^2/2 < triple P Q T := by
  by_contra! hj
  have hη' : 0 < η := hh.trans_le hη
  have hm := inside_mass hp hh (by linarith [hp.mass_le])
  obtain ⟨hi, hsub, _⟩ := hp.trim h
  have ha' : 0 < η^2/4 := by positivity
  obtain ⟨m,hme⟩ := exists_nat_gt (mass (inside P h) / (η^2/4))
  exact (not_le.mpr ((div_lt_iff₀ ha').mp hme))
    (quadratic_iteration hi hq hr hh he ht hη ha hd hsub (by linarith) hQ
      (by linarith) ((trim_cost hp hq hr h).trans hj) m)

/-- A uniform quadratic cost under the original one-scale hypotheses. -/
theorem quadratic (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1)
    (hc : 2*h ≤ c) (hc1 : c ≤ 1)
    (ht : Tested T h (c-h/2)) (hP : 3*h ≤ mass P) (hQ : 3*h ≤ mass Q)
    (hs : 1-c+5*h ≤ mass P + mass Q) :
    h^2/2 < triple P Q T :=
  quadratic_scale hp hq hr hh he le_rfl (by linarith) (by linarith)
    ht (by linarith) (by linarith) (by linarith)

end LocalPollard
