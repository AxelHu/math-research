import AnalyticOverlaps.FieldDichotomy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Positive words and the ambient space of real holomorphic fields

The domain is open for the compact convergence and real-derivative
arguments. All real-axis conditions are restricted to this domain.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Set Filter Topology

def RealOn (Ω : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, (x : ℂ) ∈ Ω → (F x).im = 0

/-- A holomorphic self-map with no critical points that preserves real
values. Neither global injectivity nor a contraction bound is assumed. -/
structure Branch (Ω : Set ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F Ω
  maps : MapsTo F Ω Ω
  noncritical : ∀ z ∈ Ω, deriv F z ≠ 0
  real : RealOn Ω F

/-- The first entry of the list is the innermost map. -/
def word {ι : Type*} (φ : ι → ℂ → ℂ) : List ι → ℂ → ℂ
  | [] => id
  | i :: w => word φ w ∘ φ i

variable {Ω : Set ℂ} {F H : ℂ → ℂ}

lemma RealOn.deriv (hf : RealOn Ω F) (ho : IsOpen Ω)
    (ha : AnalyticOnNhd ℂ F Ω) : RealOn Ω (_root_.deriv F) := by
  intro x hx
  have hd := (ha (x : ℂ) hx).differentiableAt.hasDerivAt
  have heq : (fun y : ℝ => F y) =ᶠ[𝓝 x] (fun y : ℝ => ((F y).re : ℂ)) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      (ho.mem_nhds hx)] with y hy
    exact Complex.ext rfl ((hf y hy).trans (Complex.ofReal_im _).symm)
  have he := hd.comp_ofReal.unique (hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq heq)
  exact (congrArg Complex.im he).trans (Complex.ofReal_im _)

lemma RealOn.comp (hh : RealOn Ω H) (hf : RealOn Ω F)
    (hm : MapsTo F Ω Ω) : RealOn Ω (H ∘ F) := by
  intro x hx
  have hv : ((F x).re : ℂ) = F x := by simp [Complex.ext_iff, hf x hx]
  have he := hh (F x).re (by rw [hv]; exact hm hx)
  simpa only [hv] using he

lemma Branch.regular (hf : Branch Ω F) (h0 : 0 ∈ Ω) : RegularOn Ω F where
  analytic := hf.analytic
  noncritical := hf.noncritical
  realZero := by simpa using hf.real 0 (by simpa using h0)

lemma Branch.comp (hh : Branch Ω H) (hf : Branch Ω F) :
    Branch Ω (H ∘ F) where
  analytic := hh.analytic.comp hf.analytic hf.maps
  maps := hh.maps.comp hf.maps
  noncritical z hz := by
    have h := (hh.analytic (F z) (hf.maps hz)).differentiableAt.hasDerivAt.comp z
      (hf.analytic z hz).differentiableAt.hasDerivAt
    rw [h.deriv]
    exact mul_ne_zero (hh.noncritical _ (hf.maps hz)) (hf.noncritical _ hz)
  real := hh.real.comp hf.real hf.maps

lemma branch_word {ι : Type*} {φ : ι → ℂ → ℂ}
    (hφ : ∀ i, Branch Ω (φ i)) (w : List ι) : Branch Ω (word φ w) := by
  induction w with
  | nil =>
    exact ⟨analyticOnNhd_id, mapsTo_id _, fun z _ => by simp [word],
      fun x _ => Complex.ofReal_im x⟩
  | cons i w ih => exact ih.comp (hφ i)

/-- The entire space of holomorphic fields with real traces on the
real part of the domain. -/
def ambient (Ω : Set ℂ) : Space where
  carrier := {f | AnalyticOnNhd ℂ f Ω ∧ RealOn Ω f}
  zero_mem' := ⟨analyticOnNhd_const, fun x _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    intro x hx
    simp [hf.2 x hx, hg.2 x hx]
  smul_mem' := by
    intro r f hf
    have he : r • f = (fun z : ℂ => (r : ℂ) * f z) := by
      funext z
      exact Complex.real_smul
    erw [he]
    refine ⟨analyticOnNhd_const.mul hf.1, ?_⟩
    intro x hx
    simp [Complex.mul_im, hf.2 x hx]

lemma mem_ambient : F ∈ ambient Ω ↔ AnalyticOnNhd ℂ F Ω ∧ RealOn Ω F := Iff.rfl

lemma Branch.inverseDerivative_mem (hF : Branch Ω F) (ho : IsOpen Ω) :
    inverseDerivative F ∈ ambient Ω := by
  refine ⟨hF.analytic.deriv.inv hF.noncritical, ?_⟩
  intro x hx
  simp [inverseDerivative, Complex.inv_im, hF.real.deriv ho hF.analytic x hx]

lemma lieClosed_ambient (ho : IsOpen Ω) : LieClosed (ambient Ω) where
  one := by
    rw [mem_ambient]
    rw [show power 0 = (fun _ : ℂ => 1) by funext z; exact pow_zero z]
    exact ⟨analyticOnNhd_const, fun _ _ => Complex.one_im⟩
  bracket_mem := by
    intro f g hf hg
    obtain ⟨hfa, hfr⟩ := mem_ambient.mp hf
    obtain ⟨hga, hgr⟩ := mem_ambient.mp hg
    refine ⟨(hfa.mul hga.deriv).sub (hga.mul hfa.deriv), ?_⟩
    intro x hx
    simp [bracket, Complex.mul_im, hfr x hx, hgr x hx,
      hfr.deriv ho hfa x hx, hgr.deriv ho hga x hx]

/-- Holomorphicity of the limit follows from local uniform convergence.
The reality condition needs only pointwise convergence. -/
lemma compactClosed_ambient (ho : IsOpen Ω) : CompactClosed Ω (ambient Ω) := by
  intro f g hf hconv
  have h : TendstoLocallyUniformlyOn f g atTop Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
      fun K hKΩ hK => hconv K hK hKΩ
  have hd : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) Ω :=
    Eventually.of_forall fun j => (mem_ambient.mp (hf j)).1.differentiableOn
  refine ⟨(h.differentiableOn hd ho).analyticOnNhd ho, ?_⟩
  intro x hx
  have hi := Complex.continuous_im.continuousAt.tendsto.comp (h.tendsto_at hx)
  exact tendsto_nhds_unique_of_eventuallyEq hi tendsto_const_nhds
    (Eventually.of_forall fun j => (mem_ambient.mp (hf j)).2 x hx)

end AnalyticOverlaps.Field
