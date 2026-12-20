import WeightedSpectrum.Angle
import WeightedSpectrum.Ledger

/-! The logical interface for the nonprojective argument.

The transfer assumption supplies three local information estimates
for each attempted improvement of a packet. There is no hypothesis
of fixed positive improvement upon iteration.
-/

noncomputable section
namespace WeightedSpectrum

open Set

/-- Infimizing over the positive number of retained slots
rules out a replacement for every packet. -/
theorem no_repeated_replacement {P : Set Packet} {F c γ K : ℝ}
    (hne : P.Nonempty) (hdebt : ∀ p ∈ P, 0 ≤ p.defect F c)
    (hF : 0 ≤ F) (hc : 0 ≤ c) (hγ : 0 < γ) (hK : 0 < K)
    (hrepl : ∀ p ∈ P, ∃ t ∈ P, Nonempty (Replacement p t F c γ K)) :
    False := by
  let value (p : Packet) := p.defect F c / p.slots
  let V := value '' P
  have hV : V.Nonempty := hne.image value
  have hb : BddBelow V := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact div_nonneg (hdebt p hp) p.slots_pos.le
  have hpos : 0 < γ / (2 * K) := by positivity
  obtain ⟨_, ⟨p, hp, rfl⟩, hsmall⟩ :=
    exists_lt_of_csInf_lt hV (lt_add_of_pos_right (sInf V) hpos)
  obtain ⟨t, ht, ⟨step⟩⟩ := hrepl p hp
  have hmin : sInf V ≤ value t := csInf_le hb ⟨t, ht, rfl⟩
  have hdrop : value t ≤ value p - γ / (2 * K) :=
    step.per_slot hF hc hγ hK
  linarith only [hsmall, hmin, hdrop]

/-- Input sought only below spatial saturation. -/
def HasTransfer (S : Set (ℝ × ℝ)) (B : ℝ → ℝ) : Prop :=
  ∀ c > 0, ∀ p ∈ S, 0 < p.1 → p.1 < 1 →
    score c p = envelope S c → envelope S c < B c →
    ∃ (P : Set Packet) (γ K : ℝ),
      P.Nonempty ∧ 0 < γ ∧ 0 < K ∧
      (∀ q ∈ P, 0 ≤ q.defect (envelope S c) c) ∧
      ∀ q ∈ P, ∃ t ∈ P, Nonempty (Replacement q t (envelope S c) c γ K)

/-- Every competing line with intercept at most one and nonnegative
cost is below the envelope, even at slopes having saturated maximizers. -/
theorem line_bound {S : Set (ℝ × ℝ)} {B : ℝ → ℝ}
    (hS : Admissible S) (htransfer : HasTransfer S B)
    {c₀ y z : ℝ} (hc₀ : 0 < c₀) (hy : y ≤ 1) (hz : 0 ≤ z)
    (hline : ∀ c > 0, y - c * z ≤ B c) :
    y - c₀ * z ≤ envelope S c₀ := by
  by_contra! gap
  obtain ⟨c, hcc, p, hp, hp₀, hp₁, hmax, hbelow⟩ :=
    change_coefficient hS hc₀ hy hz gap
  have hc := hc₀.trans_le hcc
  have hstrict : envelope S c < B c := by
    linarith only [gap, hbelow, hline c hc]
  obtain ⟨P, γ, K, hne, hγ, hK, hdebt, hrepl⟩ :=
    htransfer c hc p hp hp₀ hp₁ hmax hstrict
  exact no_repeated_replacement hne hdebt (hS.positive c).le hc.le hγ hK hrepl

/-- The analytic transfer identifies the stationary and spatial
formulas. Any intermediate optimization is then equal to both. -/
theorem resolve {S : Set (ℝ × ℝ)} {B : ℝ → ℝ}
    (hS : Admissible S) (htransfer : HasTransfer S B)
    {c d : ℝ} (hc : 0 < c)
    (hlower : envelope S c ≤ d) (hupper : d ≤ B c)
    (hstationary : ∃ y z : ℝ, y ≤ 1 ∧ 0 ≤ z ∧
      B c = y - c * z ∧ ∀ t > 0, y - t * z ≤ B t) :
    envelope S c = d ∧ d = B c := by
  obtain ⟨y, z, hy, hz, heq, hall⟩ := hstationary
  have h : B c ≤ envelope S c := heq ▸ line_bound hS htransfer hc hy hz hall
  exact ⟨le_antisymm hlower (hupper.trans h), le_antisymm hupper (h.trans hlower)⟩

end WeightedSpectrum
