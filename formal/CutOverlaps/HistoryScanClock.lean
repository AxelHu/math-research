import CutOverlaps.HistoryScanAxis
import CutOverlaps.HistoryDiskCancel

/-! Clock insertion between an arbitrary pair of words.
The derivative identities are needed on I, including points
off the real axis even in nominal dimension one. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

def clock (O : List A) (i : A) (p : ℕ) (B₀ : List A) :=
  O ++ (List.replicate p i ++ B₀)

def argument (φ : A → ℂ → ℂ) (r : ℂ) (p : ℕ) (B₀ : List A) (x : ℂ) :=
  r^p * RealMultipliers.word φ B₀ x

def factor (φ : A → ℂ → ℂ) (O : List A) (r : ℂ) (p : ℕ) (d : ℂ) :=
  d / (deriv (RealMultipliers.word φ O) 0 * r^p)

include g

theorem argument_in (B₀ : List A) (p : ℕ) (hx : x ∈ I) :
    argument φ r p B₀ x ∈ I := by
  rw [argument,←g.anchor p (g.base.base (g.stays B₀ hx))]
  exact g.stays _ (g.stays B₀ hx)

theorem argument_bound (B₀ : List A) (p : ℕ) (hx : x ∈ I) :
    ‖argument φ r p B₀ x‖ ≤ ‖r‖^p * g.C := by
  rw [argument,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (g.boundI (g.stays B₀ hx)) (by positivity)

theorem clock_at (O B₀ : List A) (p : ℕ) (hx : x ∈ Ω) :
    W (clock O i p B₀) x = W O (argument φ r p B₀ x) := by
  rw [clock,RealMultipliers.word_append,RealMultipliers.word_append,
    Function.comp_apply,Function.comp_apply,g.anchor p (F.maps B₀ hx)]
  rfl

theorem clock_derivative (O B₀ : List A) (p : ℕ) (hx : x ∈ I) :
    deriv (W (clock O i p B₀)) x =
      deriv (W O) (argument φ r p B₀ x) * (r^p * deriv (W B₀) x) := by
  have eq : W (clock O i p B₀) =ᶠ[𝓝 x] (W O) ∘ argument φ r p B₀ :=
    (F.op.eventually_mem (g.base.base hx)).mono fun _ hy => clock_at g O B₀ p hy
  have h := ((F.hol B₀ x (g.base.base hx)).differentiableAt.hasDerivAt).const_mul (r^p)
  have j := (F.hol O _ (g.base.base (argument_in g B₀ p hx))).differentiableAt.hasDerivAt
  exact eq.deriv_eq.trans ((j.comp x h).deriv)

theorem factor_ne (O : List A) (p : ℕ) (hd : d ≠ 0) : factor φ O r p d ≠ 0 :=
  div_ne_zero hd (mul_ne_zero (norm_pos_iff.mp (g.large O g.center))
    (pow_ne_zero _ (norm_pos_iff.mp g.base.pos)))

theorem previous (O B₀ : List A) (p : ℕ) (d : ℂ) :
    tilt φ B₀ (factor φ O r (p+1) d) r = column φ B₀ (factor φ O r p d) := by
  funext x
  have nz := norm_pos_iff.mp g.base.pos
  rw [tilt,column,column,factor,factor,pow_succ,←mul_assoc,
    ←div_div,←mul_div_assoc,mul_div_cancel₀ _ nz]

end Frame

end CutOverlaps.History.Sets.Scan
