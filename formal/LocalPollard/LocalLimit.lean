import LocalPollard.Tangent
import LocalPollard.AverageBase
import TerminalDensity.LocalAdd.Levels

open MeasureTheory Set Topology
open Filter hiding join
open scoped ENNReal
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

/-- Convergence of the marginal primitives. The interactions may
have a positive limiting cost, or need not converge at all. -/
structure Marginals (A B m : ℝ → ℝ) where
  a : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  e : ℕ → ℝ → ℝ
  ga : Profile A
  gb : Profile B
  gm : Profile m
  ha : ∀ n, Profile (a n)
  hb : ∀ n, Profile (b n)
  he : ∀ n, Profile (e n)
  ca : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun n => prim (a n) x) atTop (𝓝 (prim A x))
  cb : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun n => prim (b n) x) atTop (𝓝 (prim B x))
  ce : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun n => prim (e n) x) atTop (𝓝 (prim m x))

def chargeAt (A B m : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  sharpCost (A z.1) (m z.2) (1-B (2*z.2-z.1))

namespace Marginals
variable {A B m : ℝ → ℝ} (s : Marginals A B m)

def interaction (k n : ℕ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (avg (s.a n) (s.b n) (s.e n) (cut k) z)

theorem below {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (dA : HasDerivAt (prim A) (A x) x)
    (dB : HasDerivAt (prim B) (B (2*y-x)) (2*y-x))
    (dm : HasDerivAt (prim m) (m y) y)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ENNReal.ofReal (chargeAt A B m (x,y) - 6*h) ≤
      liminf (fun k => liminf (fun n => s.interaction k n (x,y)) atTop) atTop := by
  obtain ⟨r₁,hr₁,ha⟩ := fit_on_scales (prim_uniform s.ha s.ga s.ca)
    (show x ∈ Ioo (0 : ℝ) 2 from ⟨hx,by linarith⟩) dA hh
  obtain ⟨r₂,hr₂,hb⟩ := fit_on_scales (prim_uniform s.hb s.gb s.cb)
    (show 2*y-x ∈ Ioo (0 : ℝ) 2 from ⟨by linarith,by linarith⟩) dB hh
  obtain ⟨r₃,hr₃,he⟩ := fit_on_scales (prim_uniform s.he s.gm s.ce)
    (show y ∈ Ioo (0 : ℝ) 2 from ⟨by linarith,by linarith⟩) dm hh
  refine le_liminf_of_le (h := ?_)
  filter_upwards [cut_limit.eventually (gt_mem_nhds hr₁),cut_limit.eventually (gt_mem_nhds hr₂),
    cut_limit.eventually (gt_mem_nhds hr₃),cut_limit.eventually (gt_mem_nhds hx),
    cut_limit.eventually (gt_mem_nhds (sub_pos.mpr hy))] with k h₁ h₂ h₃ hl hu
  refine le_liminf_of_le (h := ?_)
  filter_upwards [ha _ (cut_pos k) h₁.le,hb _ (cut_pos k) h₂.le,
    he _ (cut_pos k) h₃.le] with n hn₁ hn₂ hn₃
  unfold interaction
  apply ENNReal.ofReal_le_ofReal
  have hr : cut k ≤ x ∧ x ≤ y ∧ y+cut k/2 ≤ 1 := ⟨hl.le,hxy.le,by linarith⟩
  simp only [avg,hr.1,hr.2.1,hr.2.2,and_self,if_true]
  exact sub_le_iff_le_add.mpr
    (tangent_bound (s.ha n) (s.hb n) (s.he n) (cut_pos k) hh hh'
      ⟨s.ga.nn _,s.ga.top _⟩ ⟨s.gm.nn _,s.gm.top _⟩ ⟨s.gb.nn _,s.gb.top _⟩
        hn₁ hn₃ hn₂)

theorem at_regular {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (dA : HasDerivAt (prim A) (A x) x)
    (dB : HasDerivAt (prim B) (B (2*y-x)) (2*y-x))
    (dm : HasDerivAt (prim m) (m y) y) :
    ENNReal.ofReal (chargeAt A B m (x,y)) ≤
      liminf (fun k => liminf (fun n => s.interaction k n (x,y)) atTop) atTop := by
  have hl := (tendsto_const_nhds (x := chargeAt A B m (x,y))).sub
    (cut_limit.const_mul 6)
  rw [mul_zero,sub_zero] at hl
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl)
  filter_upwards [cut_limit.eventually (gt_mem_nhds zero_lt_one)] with j hj
  exact s.below hx hxy hy dA dB dm (cut_pos j) hj.le

end Marginals

end LocalPollard
