import TerminalDensity.LocalAdd.Zoom

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

def losses (A B m : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, A x * m y * (1-B (2*y-x))

/-- A quantitative certificate in the original triangle. A failure of the
rank law at the linearized densities forces forbidden configurations. -/
theorem local_cost {A B m : ℝ → ℝ} (hA : Profile A) (hB : Profile B) (hm : Profile m)
    {a b r h l j y D E F : ℝ} {k : ℕ}
    (ha : 0 < r) (har : r ≤ a) (hab : a ≤ b) (ht : b+r/2 ≤ 1)
    (hh : 0 < h) (hk : (k : ℝ)*h = 1)
    (h₁ : 5*h ≤ l) (h₂ : 5*h ≤ j) (h₃ : 2*h ≤ 1-y) (hy : 0 ≤ y)
    (hbad : 1+8*h ≤ l+j+(1-y))
    (hf₁ : Fit A a D l r h) (hf₂ : Fit m b E j r h)
    (hf₃ : Fit B (2*b-a) F y r h) :
    r^2*h^3/4 < losses A B m := by
  have hh' : h ≤ 1 := by linarith
  have hl := hf₁.left hA ha hh hh'
  have hj := hf₂.middle hm ha hh hh'
  have hs := cubic (pre_band hA a r) (mid_band hm b r) (post_profile hB (2*b-a) r)
    hh hk h₃ (by linarith) (hf₃.last hB ha hh)
    (by linarith) (by linarith) (by linarith)
  have hv := mul_lt_mul_of_pos_left hs (mul_pos ha (half_pos ha))
  have hu := triple_rescale_le_triangle hA hB hm ha.le har hab ht
  unfold losses
  linarith only [hv, hu]

/-- Primitive convergence is pointwise and includes endpoints.
The normalized triangle penalty is the only interaction assumption. -/
structure Approximation (A B m : ℝ → ℝ) where
  incoming : ℕ → ℝ → ℝ
  outgoing : ℕ → ℝ → ℝ
  centers : ℕ → ℝ → ℝ
  inputs : ∀ n, Profile (incoming n)
  outputs : ∀ n, Profile (outgoing n)
  active : ∀ n, Profile (centers n)
  inc : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun n => prim (incoming n) x) atTop (𝓝 (prim A x))
  out : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun n => prim (outgoing n) x) atTop (𝓝 (prim B x))
  ctr : ∀ x ∈ Icc (0 : ℝ) 2, Tendsto (fun n => prim (centers n) x) atTop (𝓝 (prim m x))
  vanish : Tendsto (fun n => losses (incoming n) (outgoing n) (centers n)) atTop (𝓝 0)

namespace Approximation
variable {A B m : ℝ → ℝ} (p : Approximation A B m)
include p

theorem limit_at (ha : Profile A) (hb : Profile B) (hm : Profile m)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (dA : HasDerivAt (prim A) (A x) x)
    (dB : HasDerivAt (prim B) (B (2*y-x)) (2*y-x))
    (dm : HasDerivAt (prim m) (m y) y)
    (hA : 0 < A x) (hM : 0 < m y) : min 1 (A x + m y) ≤ B (2*y-x) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have hC : 0 < 1-B (2*y-x) := sub_pos.mpr h₁
  obtain ⟨k,t,ht,hk,hl,hj,hz,hbad⟩ := scale_choice hA hM hC (by linarith)
  obtain ⟨δ₁,hδ₁,H₁⟩ := fit_on_scales (prim_uniform p.inputs ha p.inc)
    ⟨hx,by linarith⟩ dA ht
  obtain ⟨δ₂,hδ₂,H₂⟩ := fit_on_scales (prim_uniform p.active hm p.ctr)
    ⟨by linarith,by linarith⟩ dm ht
  obtain ⟨δ₃,hδ₃,H₃⟩ := fit_on_scales (prim_uniform p.outputs hb p.out)
    ⟨by linarith,by linarith⟩ dB ht
  let r := min (min δ₁ δ₂) (min δ₃ (min x (1-y)))
  have hr : 0 < r := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (lt_min hx (sub_pos.mpr hy)))
  have her : r ≤ min δ₁ δ₂ ∧ r ≤ min δ₃ (min x (1-y)) := le_min_iff.mp le_rfl
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp her.1
  obtain ⟨hr₃,hr₄⟩ := le_min_iff.mp her.2
  obtain ⟨hrx,hry⟩ := le_min_iff.mp hr₄
  have hlow := p.vanish.eventually (gt_mem_nhds (show 0 < r^2*t^3/4 by positivity))
  obtain ⟨n,hn,h1,h2,h3⟩ :=
    (hlow.and ((H₁ r hr hr₁).and ((H₂ r hr hr₂).and (H₃ r hr hr₃)))).exists
  change losses (p.incoming n) (p.outgoing n) (p.centers n) < r^2*t^3/4 at hn
  exact hn.not_ge (local_cost (p.inputs n) (p.outputs n) (p.active n)
    hr hrx hxy.le (by linarith) ht hk hl hj hz (hb.nn _) hbad h1 h2 h3).le

end Approximation

end TerminalDensity.LocalAdd
