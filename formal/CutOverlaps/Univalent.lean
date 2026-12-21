import CutOverlaps.ComplexRoot
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A holomorphic injection has nonzero derivative. We use
a local factorization at a single point and the obstruction
to injectivity of a power of order greater than one. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Univalent

variable {x : ℂ} {f : ℂ → ℂ} {U : Set ℂ}

theorem derivative (smooth : AnalyticAt ℂ f x) (inj : InjOn f U) (near : U ∈ 𝓝 x) :
    deriv f x ≠ 0 := by
  have diff : AnalyticAt ℂ (fun z => f z - f x) x := smooth.sub analyticAt_const
  have varies : ¬ ∀ᶠ z in 𝓝 x, f z - f x = 0 := by
    intro eq
    have localU : ∀ᶠ z in 𝓝 x, z ∈ U := near
    obtain ⟨z,⟨hz,h⟩,ne⟩ := (((localU.and eq).filter_mono
      (nhdsWithin_le_nhds (s := {x}ᶜ))).and self_mem_nhdsWithin).exists
    exact ne (inj hz (mem_of_mem_nhds near) (sub_eq_zero.mp h))
  obtain ⟨n,g,smooth_g,nz,eq⟩ :=
    diff.exists_eventuallyEq_pow_smul_nonzero_iff.mpr varies
  have pos : 0 < n := by
    by_contra! no
    have z := eq.self_of_nhds
    apply nz
    simpa only [Nat.eq_zero_of_le_zero no,sub_self,pow_zero,one_smul] using z.symm
  obtain ⟨h,dh,zero,form⟩ := coordinate smooth_g nz pos
  have e : ∀ᶠ z in 𝓝 x, f z - f x = g x * h z^n := by
    filter_upwards [eq,form] with z hz hz'
    exact hz.trans hz'
  have order := order_one inj near dh zero e pos
  have p : HasDerivAt (fun z => f z - f x) (g x) x := by
    have hh := dh.hasDerivAt.const_mul (g x)
    rw [mul_one] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [e] with z hz
    rwa [order,pow_one] at hz
  have same := p.unique (smooth.hasStrictDerivAt.hasDerivAt.sub_const (f x))
  exact same ▸ nz

theorem holomorphic (smooth : DifferentiableOn ℂ f U) (inj : InjOn f U) (near : U ∈ 𝓝 x) :
    deriv f x ≠ 0 :=
  derivative (smooth.analyticAt near) inj near

end CutOverlaps.Univalent
