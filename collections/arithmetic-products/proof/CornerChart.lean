import CornerTangent

/-! A pair of prefixes with intercepts X,Y and scale r gives
(s X - Y) / r = v - s u for a slope s. Compare with v - t u at a
single slope t of the patch. This is an exact finite-scale formula. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
variable (p : Ratio)

def ribbon (R : ℝ) (n : ℕ) (t : ℝ) : Set ℝ :=
  thickening ((factor R + 1)*p.d^n) (p.tangent t)

def thin (R ε : ℝ) (n : ℕ) : Set ℝ :=
  {t | volume (p.ribbon R n t) ≤ ENNReal.ofReal ε}

theorem coordinate_small {x : ℝ} (hx : x ∈ p.F) : |x| ≤ 1 := by
  obtain ⟨w,rfl⟩ := hx
  exact abs_le.mpr (p.model.code_mem w)

theorem residual {R : ℝ} (n : ℕ) (b : Tile n) {s : ℝ} (hs : s ∈ p.patch R n b) :
    ∃ x ∈ p.F, ∃ y ∈ p.F, 1 ≤ R * |p.ternary n b.1 + p.d^n*x| ∧
    -p.ternary n b.2 / p.d^n + p.ternary n b.1 / p.d^n * s = y-s*x := by
  obtain ⟨u,v,hu,hv,hx,_,he⟩ := hs
  obtain ⟨x,h₁,h₃⟩ := p.split_code n u
  obtain ⟨y,h₂,h₄⟩ := p.split_code n v
  rw [hu] at h₃
  rw [hv] at h₄
  rw [h₃] at hx he
  rw [h₄] at he
  refine ⟨x,h₁,y,h₂,hx,?_⟩
  have hp := (pow_pos p.pos n).ne'
  field_simp
  linarith

theorem projection_bound {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : R*p.d^n < 1/2)
    (b : Tile n) {t : ℝ} (ht : t ∈ p.patch R n b) :
    p.ternary n b.1 / p.d^n ≠ 0 ∧
    |(p.ternary n b.1 / p.d^n)⁻¹| ≤ 2*R*p.d^n := by
  obtain ⟨x,hx,_,_,h,_⟩ := p.residual n b ht
  have hp := pow_pos p.pos n
  have hh : |p.d^n*x| ≤ p.d^n := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (p.coordinate_small hx)
  have he := (abs_add_le (p.ternary n b.1) (p.d^n*x)).trans
    (add_le_add le_rfl hh)
  have h₀ : 1 < 2*R*|p.ternary n b.1| := by
    linarith [mul_le_mul_of_nonneg_left he hr.le]
  have hz : p.ternary n b.1 ≠ 0 := by
    intro hz
    rw [hz,abs_zero,mul_zero] at h₀
    norm_num at h₀
  refine ⟨div_ne_zero hz hp.ne',?_⟩
  rw [inv_div, abs_div, abs_of_pos hp, div_le_iff₀ (abs_pos.mpr hz)]
  linarith [mul_le_mul_of_nonneg_right h₀.le hp.le]

theorem patch_ribbon {R : ℝ} (hr : 0 < R) (n : ℕ) (b : Tile n) {t : ℝ}
    (ht : t ∈ p.patch R n b) :
    p.patch R n b ⊆ (fun s => p.ternary n b.1 / p.d^n * s) ⁻¹'
      ((fun z => -p.ternary n b.2 / p.d^n + z) ⁻¹' p.ribbon R n t) := by
  intro s hs
  obtain ⟨x,hx,y,hy,_,he⟩ := p.residual n b hs
  rw [mem_preimage,mem_preimage,he]
  apply mem_thickening_iff.mpr
  refine ⟨y-t*x,⟨x,hx,y,hy,rfl⟩,?_⟩
  rw [Real.dist_eq,show y-s*x-(y-t*x) = -(s-t)*x by ring,abs_mul,abs_neg]
  have hw := mul_le_of_le_one_right (abs_nonneg (s-t)) (p.coordinate_small hx)
  exact hw.trans_lt ((p.patch_bound hr.le b hs ht).trans_lt (by linarith [pow_pos p.pos n]))

theorem patch_price {R : ℝ} (hr : 0 < R) {n : ℕ} (hn : R*p.d^n < 1/2) (ε : ℝ)
    (b : Tile n) :
    volume (p.patch R n b ∩ p.thin R ε n) ≤ ENNReal.ofReal (2*R*p.d^n*ε) := by
  rcases (p.patch R n b ∩ p.thin R ε n).eq_empty_or_nonempty with hh|⟨t,ht,ht'⟩
  · rw [hh,measure_empty]
    exact zero_le _
  have hp := pow_pos p.pos n
  obtain ⟨hz,hbound⟩ := p.projection_bound hr hn b ht
  apply (measure_mono (inter_subset_left.trans (p.patch_ribbon hr n b ht))).trans
  rw [Real.volume_preimage_mul_left hz,measure_preimage_add,
    ENNReal.ofReal_mul (show 0 ≤ 2*R*p.d^n by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hbound) ht'

end Ratio
end CornerProjection
