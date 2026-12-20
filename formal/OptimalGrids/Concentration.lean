import OptimalGrids.Phase

/-!
A finite weighted form of the passage from the discrete heat estimate
to concentration near the division points. The weak estimate for the
spatial second difference is an explicit hypothesis.
-/

noncomputable section

namespace OptimalGrids

open Finset

def energy (P : ℕ) (E z : ℂ) :=
  ‖z-E‖^2 + ‖z^P-E‖^2 + ‖z^(2*P+1)-E‖^2

def lapSize (P : ℕ) (z : ℂ) :=
  ‖z^((2*P+1)*(2*P+1)) - 2*(z^(2*P+1))⁻¹ + z‖

def divisionDist (P : ℕ) (z : ℂ) :=
  ‖(z^(P+1))^(P+1)-1‖

def alarm (t x : ℝ) := if t < x then (1:ℝ) else 0

theorem alarm_bound {x y a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (h : 4*x ≤ y+14*a) :
    2*t*alarm t x ≤ 2*t*alarm (2*t) y + 14*a := by
  unfold alarm
  split <;> split <;> linarith

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

def tail (s : Finset Ω) (w f : Ω → ℝ) (v : ℝ) :=
  ∑ x ∈ s, w x * alarm v (f x)

theorem division_tail (hw : ∀ x ∈ s, 0 ≤ w x)
    {E : ℂ} (hE : ‖E‖ = 1) (he : E^2 = 1)
    (P : ℕ) (z : Ω → ℂ) (hz : ∀ x ∈ s, ‖z x‖ = 1)
    {C D : ℝ}
    (hheat : ∀ v > 0, v * tail s w (lapSize P ∘ z) v ≤ C * D)
    (hcost : ∑ x ∈ s, w x * energy P E (z x ^ (P+1)) ≤ 3 * D)
    {v : ℝ} (hv : 0 < v) :
    v * tail s w (divisionDist P ∘ z) v ≤ (C/2 + 21) * D := by
  have hpt (x : Ω) (hx : x ∈ s) :
      2*v*(w x * alarm v ((divisionDist P ∘ z) x)) ≤
      2*v*(w x * alarm (2*v) ((lapSize P ∘ z) x)) +
      14*(w x * energy P E (z x ^ (P+1))) := by
    have hn : 0 ≤ energy P E (z x ^ (P+1)) := by unfold energy; positivity
    have h := alarm_bound (x := (divisionDist P ∘ z) x) (y := (lapSize P ∘ z) x)
      hv hn (phase_recovery (hz x hx) hE he P)
    linarith [mul_le_mul_of_nonneg_left h (hw x hx)]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have h := hheat (2*v) (by positivity)
  unfold tail at *
  linarith

end OptimalGrids
