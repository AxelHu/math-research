import TerminalDensity.LocalAdd.Weak
import TerminalDensity.LocalAdd.Rescale

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

variable {A B m : ℝ → ℝ} {a b d r h : ℝ}

/-- Only increments of normalized primitives are needed.
The offset in a chart is allowed to range all the way to 2r. -/
def Fit (F : ℝ → ℝ) (x D l r h : ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ 2*r → |prim F (x+v) - D - l*v| ≤ h^2*r/4

theorem fit_on_scales {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hu : TendstoUniformlyOn (fun n => prim (G n)) (prim F) atTop (Icc 0 2))
    (hx : a ∈ Ioo (0 : ℝ) 2) (hd : HasDerivAt (prim F) (F a) a)
    (hh : 0 < h) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ᶠ n in atTop, Fit (G n) a (prim F a) (F a) r h := by
  obtain ⟨δ,hδ,hD⟩ := derivative_disk hd (ε := h^2/8) (by positivity)
  refine ⟨min δ (min (a/2) ((2-a)/2)), lt_min hδ
    (lt_min (by linarith [hx.1]) (by linarith [hx.2])), ?_⟩
  intro r hr hbound
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hbound
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (h^2*r/8) (by positivity)] with n hn
  intro v hv
  have hloc : a + v ∈ Icc (0 : ℝ) 2 := by
    obtain ⟨hl,hh'⟩ := abs_le.mp hv
    constructor <;> linarith
  have hv₁ := hn _ hloc
  rw [Real.dist_eq] at hv₁
  have hv₂ := hD r hr h₁ v hv
  obtain ⟨hl₁,hu₁⟩ := abs_lt.mp hv₁
  obtain ⟨hl₂,hu₂⟩ := abs_le.mp hv₂
  exact abs_le.mpr ⟨by linarith only [hl₂, hu₁], by linarith only [hu₂, hl₁]⟩

theorem Fit.left (hA : Profile A) {l D : ℝ} (hf : Fit A a D l r h)
    (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1) : l - h ≤ mass (pre A a r) := by
  have h₁ := (abs_le.mp (hf 0 (by rw [abs_zero]; linarith))).1
  have h₂ := (abs_le.mp (hf (-r) (by rw [abs_neg, abs_of_pos hr]; linarith))).2
  rw [add_zero] at h₁
  rw [← sub_eq_add_neg] at h₂
  have he := mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) hr.le
  apply le_of_mul_le_mul_left _ hr
  rw [pre_mass hA]
  linarith only [h₁,h₂,he,mul_pos hh hr]

theorem Fit.middle (hm : Profile m) {l D : ℝ} (hf : Fit m b D l r h)
    (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1) : l - h ≤ mass (mid m b r) := by
  have h₁ := (abs_le.mp (hf 0 (by rw [abs_zero]; linarith))).2
  have h₂ := (abs_le.mp (hf (r/2) (by rw [abs_of_pos (half_pos hr)]; linarith))).1
  rw [add_zero] at h₁
  have he := mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) hr.le
  apply le_of_mul_le_mul_left _ (half_pos hr)
  rw [mid_mass hm]
  linarith only [h₁,h₂,he]

theorem Fit.last (hB : Profile B) {l D : ℝ} (hf : Fit B d D l r h)
    (hr : 0 < r) (hh : 0 < h) :
    Tested (post B d r) h (1-l-h/2) := by
  intro u hu hv
  have hs : |r*u| ≤ 2*r := by
    rw [abs_of_nonneg (mul_nonneg hr.le hu), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have ht : |r*(u+h)| ≤ 2*r := by
    rw [abs_of_nonneg (mul_nonneg hr.le (add_nonneg hu hh.le)), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hv hr.le
  apply le_of_mul_le_mul_left _ hr
  rw [post_block hB]
  linarith only [(abs_le.mp (hf _ hs)).1,(abs_le.mp (hf _ ht)).2]

end TerminalDensity.LocalAdd
