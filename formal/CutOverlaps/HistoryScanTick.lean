import CutOverlaps.HistoryScanTwice

/-! Charge every insertion at the origin. An entire composition
costs at most one distortion toll more or less than the sum
of the charges. -/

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

open Shield (toll)

def charge (φ : A → ℂ → ℂ) (P : List A) := bits ‖deriv (RealMultipliers.word φ P) 0‖

theorem binary_product {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    bits (x*y) = bits x + bits y := by
  rw [bits,bits,bits,Real.log_mul a.ne' b.ne',neg_add,add_div]

theorem rate (r : ℂ) (p : ℕ) : bits (‖r‖^p) = (p:ℝ)*bits ‖r‖ := by
  rw [bits,bits,Real.log_pow]
  ring

include g

theorem depth_eq (O B₀ : List A) (p : ℕ) :
    depth φ O B₀ r p = charge φ O + p*bits ‖r‖ + charge φ B₀ := by
  have h := g.large O g.center
  have m := pow_pos g.base.pos p
  rw [depth,size,binary_product (mul_pos h m) (g.large B₀ g.center),binary_product h m,rate]
  rfl

theorem rate_pos : 0 < bits ‖r‖ :=
  div_pos (neg_pos.mpr (Real.log_neg g.base.pos g.base.small)) log_two_pos

theorem compare (P : List A) (hx : x ∈ V) (hy : y ∈ V) :
    bits ‖deriv (W P) x‖ ≤ bits ‖deriv (W P) y‖ + toll g.data := by
  have d := (g.derivatives P hx hy).upper
  have e := anti (g.large P hy) d
  rw [binary_product (zero_lt_one.trans_le g.data.large) (g.large P hx)] at e
  unfold bits toll DistinctPressure.Pressure.bits at *
  simp only [neg_div] at *
  linarith only [e]

theorem appended (P Q : List A) :
    |charge φ (P++Q) - (charge φ P + charge φ Q)| ≤ toll g.data := by
  have loc := g.wide Q g.center
  have h := Shield.cost_append g.base P Q g.origin
  change |Shield.cost φ (P++Q) 0 - (Shield.cost φ P 0 + Shield.cost φ Q 0)| ≤ _
  rw [h]
  unfold Shield.cost
  exact abs_le.mpr ⟨by linarith only [compare g P g.center loc],
    by linarith only [compare g P loc g.center]⟩

theorem clock_charge (O B₀ : List A) (p : ℕ) :
    |charge φ (clock O i p B₀) - depth φ O B₀ r p| ≤ toll g.data := by
  have loc := g.base.sys.sub (argument_in g B₀ p g.origin)
  have h := g.large O loc
  have d := g.large B₀ g.center
  have m := pow_pos g.base.pos p
  rw [charge,clock_derivative g _ _ _ g.origin,norm_mul,norm_mul,norm_pow,
    binary_product h (mul_pos m d),binary_product m d,rate,depth_eq g,charge,charge]
  exact abs_le.mpr ⟨by linarith only [compare g O g.center loc],
    by linarith only [compare g O loc g.center]⟩

end Frame

end CutOverlaps.History.Sets.Scan
