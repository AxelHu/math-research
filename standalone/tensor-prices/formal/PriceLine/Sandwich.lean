module

public import PriceLine.Length

/-!
# Prices from direct reports and three-site tags

The input to the price calculation is the movement inequality for the
two complete words and the reversible middle relay. Its final registers
are one endpoint pair and independent three-site tags. Their logarithmic
sizes are H and w. The endpoint entries of w may be set to zero.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset Real

variable {n : ℕ} {X : Type*} [PseudoMetricSpace X] (x : Fin (n+1) → X)

/-- Unreduced account of the protocol. The left side is the price of
the final tags and the right side is the original price plus movements. -/
def Account (P H reportsCost : ℝ) (w : Fin (n+1) → ℝ) : Prop :=
  span x * H + (∑ i, (fromLeft x i + toRight x i + span x) / 2 * w i) ≤
    P + reportsCost + ∑ i, (fromLeft x i + toRight x i) * w i

def relayLoss (w : Fin (n+1) → ℝ) : ℝ := (∑ i, excess x i * w i) / 2

theorem direct_lower {P H reportsCost : ℝ} {w : Fin (n+1) → ℝ}
    (h : Account x P H reportsCost w) :
    span x * H - reportsCost - relayLoss x w ≤ P := by
  have hc : (∑ i, (fromLeft x i + toRight x i + span x) / 2 * w i) + relayLoss x w =
      ∑ i, (fromLeft x i + toRight x i) * w i := by
    simp only [relayLoss,div_eq_mul_inv,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [excess]; ring
  unfold Account at h
  linarith only [h,hc]

theorem relayLoss_le {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    relayLoss x w ≤ detour x * (∑ i, w i) / 2 := by
  rw [relayLoss,mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (excess_le x i) (hw i)) (by norm_num)

theorem relayLoss_zero {w : Fin (n+1) → ℝ} (hd : detour x = 0) : relayLoss x w = 0 := by
  have h (i) : excess x i = 0 :=
    le_antisymm ((excess_le x i).trans hd.le) (excess_nonneg x i)
  simp [relayLoss,h]

variable {C : Type*} [Group C] [Finite C] {A : Fin (n+1) → Type*}
variable [∀ i, Group (A i)] [∀ i, Finite (A i)] {l : ∀ i, C →* A i}
variable {P : ℝ} {w : Fin (n+1) → ℝ}

/-- The route in the account goes directly to the endpoints. Replacing
it by the broken path can only weaken the lower estimate. -/
theorem Separates.lower (h : Separates l)
    (hp : Account x P (log (Nat.card C)) (reports l (fromLeft x) (toRight x)) w) :
    cutSum l (edge x) - detour x * log (Nat.card C) - relayLoss x w ≤ P := by
  have hh := reports_mono l (fromLeft_le x) (toRight_le x)
  rw [h.report_price] at hh
  rw [detour,sub_mul]
  linarith only [hh,direct_lower x hp]

/-- If the cut-rank upper bound agrees with the unphased cut sum, a
zero detour forces equality even at repeated sites. -/
theorem Separates.exact (h : Separates l)
    (hp : Account x P (log (Nat.card C)) (reports l (fromLeft x) (toRight x)) w)
    (hu : P ≤ cutSum l (edge x)) (hd : detour x = 0) : P = cutSum l (edge x) := by
  have hl := h.lower x hp
  rw [hd,zero_mul,sub_zero,relayLoss_zero x hd,sub_zero] at hl
  exact le_antisymm hu hl

/-- The ordered real-line case. -/
theorem Separates.on_line {y : Fin (n+1) → ℝ} (h : Separates l) (hy : Monotone y)
    (hp : Account y P (log (Nat.card C)) (reports l (fromLeft y) (toRight y)) w)
    (hu : P ≤ cutSum l (edge y)) : P = cutSum l (edge y) :=
  h.exact y hp hu (detour_sorted hy)

end PhasePrices.Line
