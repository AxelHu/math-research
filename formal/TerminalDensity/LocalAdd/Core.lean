import TerminalDensity.LocalAdd.Control
import TerminalDensity.LocalAdd.Transform

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q T : ℝ → ℝ} {h η c : ℝ} {n : ℕ}

/-- A single choice of support and of averaging length works throughout
the descent. No error grows with the number of intersections. -/
theorem iterate (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hη : 0 < η) (hh : 0 < h) (he : (n : ℝ)*h = 1) (hhη : h ≤ η)
    (hc : 2*η ≤ c) (hc1 : c ≤ 1)
    (ht : Tested T h (c-η/2)) (hP : η^2 ≤ mass P) (hQ : η^2 ≤ mass Q)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hJ : triple P Q T ≤ η^2*h/2) (hs : 1-c+3*η ≤ mass P + mass Q)
    (m : ℕ) : (m : ℝ)*(2*η^2) ≤ mass P := by
  induction m generalizing P Q with
  | zero => simpa only [Nat.cast_zero, zero_mul] using hp.mass_nn
  | succ m ih =>
    obtain ⟨t, hsmall, hlo, hhi⟩ :=
      good_shift hp hq hr hη hh he hhη hc hc1 ht hP hQ hJ hs
    obtain ⟨hm,hj,hin',hmass,hjoin,hsum,hnew⟩ :=
      inner_transform hp hq hr hin hsmall
    have hi := ih hm hj (hlo.trans_eq hmass.symm) (hQ.trans hjoin)
      hin' (hnew.trans hJ) (hs.trans_eq hsum)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hi,hhi,hmass]

theorem interior (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hη : 0 < η) (hh : 0 < h) (he : (n : ℝ)*h = 1) (hhη : h ≤ η)
    (hc : 2*η ≤ c) (hc1 : c ≤ 1)
    (ht : Tested T h (c-η/2)) (hP : η^2 ≤ mass P) (hQ : η^2 ≤ mass Q)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hs : 1-c+3*η ≤ mass P + mass Q) :
    η^2*h/2 < triple P Q T := by
  by_contra! hJ
  have ha : 0 < 2*η^2 := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (mass P / (2*η^2))
  exact (not_le.mpr ((div_lt_iff₀ ha).mp hm))
    (iterate hp hq hr hη hh he hhη hc hc1 ht hP hQ hin hJ hs m)

def inside (P : ℝ → ℝ) (h : ℝ) : ℝ → ℝ :=
  (Icc h (1-h)).indicator P

theorem Band.trim (hp : Band P) (h : ℝ) :
    Band (inside P h) ∧ (∀ x ∉ Icc h (1-h), inside P h x = 0) ∧
      (∀ x, inside P h x ≤ P x) := by
  have bound (x : ℝ) : inside P h x ≤ P x := by
    by_cases he : x ∈ Icc h (1-h)
    · exact (indicator_of_mem he P).le
    simpa only [inside,indicator_of_notMem he] using hp.nn x
  have hn : ∀ x, 0 ≤ inside P h x := indicator_nonneg (fun x _ => hp.nn x)
  refine ⟨⟨⟨hp.meas.indicator measurableSet_Icc, hn, fun x => (bound x).trans
    (hp.top x)⟩, ?_⟩, fun _ hx => indicator_of_notMem hx _, bound⟩
  intro x hx
  exact le_antisymm ((bound x).trans_eq (hp.out x hx)) (hn x)

theorem inside_mass (hp : Band P) (hh : 0 < h) (hh1 : 2*h ≤ 1) :
    mass P - 2*h ≤ mass (inside P h) := by
  have hlo := hp.lip.dist_le_mul h 0
  have hhi := hp.lip.dist_le_mul 1 (1-h)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero, prim_zero, sub_sub_cancel,
    abs_of_pos hh] at hlo hhi
  have hm : mass (inside P h) = prim P (1-h) - prim P h := by
    unfold inside mass
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, hp.diff,
      intervalIntegral.integral_of_le (by linarith : h ≤ 1-h)]
  rw [hm, hp.mass_eq]
  change prim P 1 - 2*h ≤ _
  linarith only [(abs_le.mp hlo).2,(abs_le.mp hhi).2]

theorem trim_cost (hp : Band P) (hq : Band Q) (hr : Profile T) (h : ℝ) :
    triple (inside P h) Q T ≤ triple P Q T := by
  have hnew := triple_int (hp.trim h).1.int hq.int hr
  have horig := triple_int hp.int hq.int hr
  have hb := integral_mono hnew horig (by
    intro z
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hp.trim h).2.2 z.1) (hq.nn z.2)) (hr.nn _))
  rw [integral_prod _ hnew, integral_prod _ horig] at hb
  exact hb

theorem single_scale (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hη : 0 < η) (hh : 0 < h) (he : (n : ℝ)*h = 1) (hhη : h ≤ η)
    (hc : 2*η ≤ c) (hc1 : c ≤ 1)
    (ht : Tested T h (c-η/2)) (hP : η^2+2*h ≤ mass P) (hQ : η^2 ≤ mass Q)
    (hs : 1-c+3*η+2*h ≤ mass P + mass Q) :
    η^2*h/2 < triple P Q T := by
  have hm := inside_mass hp hh (by linarith)
  obtain ⟨hi, hsub, _⟩ := hp.trim h
  exact lt_of_lt_of_le (interior hi hq hr hη hh he hhη hc hc1 ht (by linarith) hQ
    hsub (by linarith)) (trim_cost hp hq hr h)

end TerminalDensity.LocalAdd
