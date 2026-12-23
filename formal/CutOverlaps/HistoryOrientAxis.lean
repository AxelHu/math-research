import CutOverlaps.HistoryOrientPair

/-! In the real case, the logarithmic ratio can change its argument
only by multiples of π. A short edge therefore has no imaginary part.
No connectedness of the real part of the domain is needed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

theorem axis_derivative (g : Disks.Ground F K D I V i r) (one : D = 1)
    (U : List A) (hz : z ∈ K) : (deriv (W U) z).im = 0 := by
  obtain ⟨E,op,sub,inside,_,stable⟩ := g.base.axis one
  obtain ⟨t,ht,rfl⟩ := sub hz
  have hd := (F.hol U _ (inside (mem_image_of_mem _ ht))).differentiableAt.hasDerivAt
  have eq : (fun y : ℝ => W U y) =ᶠ[𝓝 t] fun y : ℝ => ((W U y).re : ℂ) := by
    filter_upwards [op.eventually_mem ht] with y hy
    obtain ⟨x,_,e⟩ := invariant_word stable U (mem_image_of_mem _ hy)
    rw [←e,Complex.ofReal_re]
  have e := hd.comp_ofReal.unique (hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq eq)
  exact (congrArg Complex.im e).trans (Complex.ofReal_im _)

theorem LogPair.axis (p : LogPair φ V L) (g : Disks.Ground F K D I V i r)
    (one : D = 1) (U : List A) (hz : z ∈ K) :
    Real.sin (p.G U z).im = 0 := by
  have hv := g.base.sys.sub (interior_subset (g.base.sub hz))
  have h : (Complex.exp (p.G U z)).im = 0 := by
    rw [p.exp _ _ hv,Complex.div_im,axis_derivative g one _ hz,axis_derivative g one _ hz]
    ring
  rw [Complex.exp_im] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

theorem LogPair.axis_dist (p : LogPair φ V L) (g : Disks.Ground F K D I V i r)
    (one : D = 1) (U : List A) (hz : z ∈ K) (hw : w ∈ K)
    (small : dist (p.G U z) (p.G U w) < Real.pi) :
    |(p.G U z).re - (p.G U w).re| = dist (p.G U z) (p.G U w) := by
  let d := p.G U z - p.G U w
  rw [dist_eq_norm] at small ⊢
  have b := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm d) small)
  have h : d.im = 0 := by
    rw [← Real.sin_eq_zero_iff_of_lt_of_lt b.1 b.2]
    simp only [d,Complex.sub_im,Real.sin_sub,p.axis g one U hz,p.axis g one U hw,
      zero_mul,mul_zero,sub_zero]
  have e : (d.re : ℂ) = d := by
    apply Complex.ext
    · rfl
    · exact h.symm
  exact (Complex.norm_real _).symm.trans (congrArg norm e)

end CutOverlaps.History.Oriented
