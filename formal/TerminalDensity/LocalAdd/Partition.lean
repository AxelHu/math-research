import TerminalDensity.LocalAdd.Window
import TerminalDensity.LocalAdd.Overlap

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {P Q : ℝ → ℝ} {h C : ℝ} {n : ℕ}

def nearAvg (Q : ℝ → ℝ) (h x : ℝ) := ∫ y in x-h..x+h, Q y

theorem block_sum (hP : Integrable P) (hs : ∀ x ∉ Icc (0 : ℝ) 1, P x = 0)
    (he : (n : ℝ) * h = 1) :
    ∑ i ∈ Finset.range n, block P (i*h) h = mass P := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i : ℝ)*h) (n := n) (f := P) (μ := volume)
    (fun _ _ => hP.intervalIntegrable)
  simp only [Nat.cast_zero, zero_mul, he, Nat.cast_succ, add_mul, one_mul] at hsum
  rw [show mass P = ∫ x in (0 : ℝ)..1, P x from ?_]
  · exact hsum
  unfold mass
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm

theorem Band.total (hp : Band P) (hcap : Cap P h C) (he : (n : ℝ)*h = 1) :
    mass P ≤ C := by
  rw [← block_sum hp.int hp.out he]
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hcap (i*h))).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_left_comm, he, mul_one]

theorem nearAvg_nn (hq : Band Q) (hh : 0 < h) (x : ℝ) : 0 ≤ nearAvg Q h x :=
  intervalIntegral.integral_nonneg (by linarith : x-h ≤ x+h) (fun y _ => hq.nn y)

theorem nearAvg_le (hq : Band Q) (hc : Cap Q h C) (x : ℝ) :
    nearAvg Q h x ≤ 2*h*C := by
  have h1 := hc (x-h)
  have h2 := hc x
  unfold block at h1 h2
  rw [sub_add_cancel] at h1
  unfold nearAvg
  rw [← intervalIntegral.integral_add_adjacent_intervals (hq.ii (x-h) x) (hq.ii x (x+h))]
  linarith only [h1,h2]

theorem near_product_int (hp : Band P) (hq : Band Q) (hh : 0 < h) (hc : Cap Q h C) :
    Integrable (fun x => P x * nearAvg Q h x) := by
  have hm : Continuous (nearAvg Q h) := by
    have hfun : nearAvg Q h = fun x => prim Q (x+h) - prim Q (x-h) := by
      ext x
      exact (hq.diff (x-h) (x+h)).symm
    rw [hfun]
    exact (hq.cont.comp (continuous_id.add continuous_const)).sub
      (hq.cont.comp (continuous_id.sub continuous_const))
  apply hp.int.mul_bdd (c := 2*h*C) hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (nearAvg_nn hq hh x)]
  exact nearAvg_le hq hc x

theorem near_product_le (hp : Band P) (hq : Band Q) (hh : 0 < h) (hc : Cap Q h C) :
    mass (fun x => P x * nearAvg Q h x) ≤ 2*h*C * mass P := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono (near_product_int hp hq hh hc) (hp.int.const_mul _) ?_
  intro x
  change P x * nearAvg Q h x ≤ 2*h*C * P x
  rw [mul_comm (P x)]
  exact mul_le_mul_of_nonneg_right (nearAvg_le hq hc x) (hp.nn x)

theorem near_cell (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (hc : Cap P h C) (hd : Cap Q h C) (a : ℝ) :
    C*h*(block P a h + block Q a h - C*h) ≤
      block (fun x => P x * nearAvg Q h x) a h := by
  have hl : C*h*(block P a h + block Q a h - C*h) ≤ block P a h * block Q a h := by
    linarith only [mul_nonneg (sub_nonneg.mpr (hc a)) (sub_nonneg.mpr (hd a))]
  apply hl.trans
  change (∫ x in a..a+h, P x) * block Q a h ≤ ∫ x in a..a+h, P x * nearAvg Q h x
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on (by linarith) ((hp.ii _ _).mul_const _)
    (near_product_int hp hq hh hd).intervalIntegrable
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hp.nn x)
  apply intervalIntegral.integral_mono_interval (by linarith [hx.2]) (by linarith)
    (by linarith [hx.1]) (ae_of_all _ hq.nn) (hq.ii _ _)

end TerminalDensity.LocalAdd
