import CutOverlaps.PlaceSelectGuardTransport
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Pulling the space of actual comparisons back along a real
contraction preserves the Lie and compact-closure conditions. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

variable {b : ℝ} {G : Space}

def scaled (b : ℝ) (G : Space) : Space where
  carrier := {g | (fun z : ℂ => g (b*z)) ∈ G}
  zero_mem' := G.zero_mem
  add_mem' := fun hu hv => G.add_mem hu hv
  smul_mem' := fun c _ hu => G.smul_mem c hu

theorem scaled_lie (nz : b ≠ 0) (L : LieClosed G) : LieClosed (scaled b G) := by
  refine ⟨?_,?_⟩
  · show (fun z : ℂ => power 0 (b*z)) ∈ G
    simpa [power] using L.one
  intro g h hg hh
  show (fun z : ℂ => bracket g h (b*z)) ∈ G
  apply (G.smul_mem_iff nz).mp
  have hg' : (fun z : ℂ => g (b*z)) ∈ G := hg
  have hh' : (fun z : ℂ => h (b*z)) ∈ G := hh
  convert L.bracket_mem hg' hh' using 1
  funext z
  simp only [Pi.smul_apply,bracket,deriv_comp_mul_left,smul_eq_mul]
  erw [Complex.real_smul]
  ring

theorem scaled_closed (into : MapsTo (fun z : ℂ => b*z) Ω I)
    (closed : CompactClosed Ω G) : CompactClosed I (scaled b G) := by
  intro F g h conv
  refine closed (fun j z => F j (b*z)) (fun z => g (b*z)) h ?_
  intro K hc hs
  have lim := conv _ (hc.image (continuous_const.mul continuous_id)) (into.mono_left hs).image_subset
  rw [Metric.tendstoUniformlyOn_iff] at lim ⊢
  intro ε pos
  filter_upwards [lim ε pos] with j hj z hz
  exact hj _ (mem_image_of_mem _ hz)

theorem scaled_full (nz : b ≠ 0) (all : AllPolynomials (scaled b G)) :
    AllPolynomials G := by
  apply allPolynomials_of_powers
  intro n
  have h : (fun z : ℂ => power n (b*z)) ∈ G := by
    have hp := all (Polynomial.X^n)
    simpa [power] using hp
  apply (G.smul_mem_iff (pow_ne_zero n nz)).mp
  convert h using 1
  funext z
  erw [Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,power,power,mul_pow]

end CutOverlaps.History.Sets.Shield
