import LocalPollard.Dilate
import TerminalDensity.LocalAdd.Zoom

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {p q p' q' a b e : ℝ}

theorem sharp_mono (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (h₁ : p ≤ p') (h₂ : q ≤ q') (h₃ : a ≤ b) :
    sharpCost p q a ≤ sharpCost p' q' b := by
  obtain ⟨hn,hp',hq',ha'⟩ := centre_ok hp hq ha
  exact le_trans (mul_le_mul_of_nonneg_left (show p + q + a - 1 - centre p q a ≤
    p' + q' + b - 1 - centre p q a by linarith) hn)
    (trial_optimal hn (hp'.trans h₁) (hq'.trans h₂) (ha'.trans h₃))

theorem sharp_one_sided (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hp' : 0 ≤ p') (he : 0 ≤ e) (h : p - e ≤ p') :
    sharpCost p q a ≤ sharpCost p' q a + e := by
  let u := min p p'
  have hu : 0 ≤ u := le_min hp.1 hp'
  have ht := sharpCost_drop hu (min_le_left _ _) hq ha
  have hm := sharp_mono hu hq.1 ha.1 (min_le_right _ _) le_rfl le_rfl
  exact ht.trans (add_le_add hm (sub_le_iff_le_add.mpr (by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (le_min (sub_le_self p he) h))))

theorem sharp_near (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hx : p-e ≤ p') (hy : q-e ≤ q') (hz : a-e ≤ b) :
    sharpCost p q a ≤ sharpCost p' q' b + 3*e := by
  have h₁ := sharp_one_sided hp hq ha hp'.1 he hx
  have h₂ := sharp_one_sided hq hp' ha hq'.1 he hy
  have h₃ := sharp_one_sided ha hq' hp' hb he hz
  rw [sharpCost_swap q,sharpCost_swap q'] at h₂
  rw [sharpCost_turn a,sharpCost_turn b] at h₃
  linarith only [h₁,h₂,h₃]

theorem tangent_bound {A B m : ℝ → ℝ}
    (hA : Profile A) (hB : Profile B) (hm : Profile m)
    {x y h r D E F : ℝ} (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1)
    (hf₁ : Fit A x D p r h) (hf₂ : Fit m y E q r h)
    (hf₃ : Fit B (2*y-x) F a r h) :
    sharpCost p q (1-a) ≤
      triple (pre A x r) (mid m y r) (post B (2*y-x) r) + 6*h := by
  have hu := pre_band hA x r
  have hv := mid_band hm y r
  have hw := post_profile hB (2*y-x) r
  let c := max 0 (1-a-h/2)
  have hc : c ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [ha.1])⟩
  have ht : Tested (post B (2*y-x) r) h c := by
    intro u hlu hru
    unfold c
    rw [max_mul_of_nonneg _ _ hh.le, zero_mul]
    exact max_le (intervalIntegral.integral_nonneg
      (show u ≤ u+h by linarith) fun z _ => hw.nn z) (hf₃.last hB hr hh u hlu hru)
  have hl := sharp_near hp hq ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    ⟨hu.mass_nn,hu.mass_le⟩ ⟨hv.mass_nn,hv.mass_le⟩ hc.1 hh.le
    (hf₁.left hA hr hh hh') (hf₂.middle hm hr hh hh')
    ((show 1-a-h ≤ 1-a-h/2 by linarith).trans (le_max_right _ _))
  linarith only [hl,pollard_any_uniform hu hv hw hh hh' hc.1 hc.2 ht]

end LocalPollard
