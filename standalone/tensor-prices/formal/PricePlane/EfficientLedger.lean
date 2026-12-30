module

public import PricePlane.Efficient
public import PricePlane.Ledger

/-!
# Output coefficient one

The middle gate contributes at most half the logarithmic dimension
plus the constant log(2)/2, at every station. The decoder contributes
the other half. All returns and projections are unchanged.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Layout

open Filter Real Fintype

variable {Z : Type*} {m : ℕ} [Fintype Z] (L : Layout Z m)

def efficient (A lam : ℝ) (n h : ℕ) :=
  n * L.start A + L.moves A * log h +
  (∑ i, ((length (west A (i.val+2) (L.t i).2) (L.t i) +
     length (L.t i) (east A (i.val+2) (L.t i).2)) * log 2 +
     lam*n*log (L.d i) + lam/2*log 2)) +
  lam/2 * deficit L.records n h - 2*((m : ℝ)+1)*A*log h

theorem efficient_eq (A lam : ℝ) (n h : ℕ) :
    L.efficient A lam n h =
      L.net A lam n h - n*(lam/2*L.output) + m*(lam/2*log 2) := by
  unfold efficient net output
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,card_fin,nsmul_eq_mul]
  ring

def perCopy (A lam : ℝ) (r : ℕ) :=
  L.efficient A lam (L.records*r) (typeSize (Fin L.records) r) / ((L.records*r : ℕ) : ℝ)

theorem efficient_asymptotic (lam : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, 0 < A ∧ (∀ j, |(L.z j).1| ≤ A/2) ∧
      (∀ i, |(L.t i).1| ≤ (i.val+2)*A) ∧
      ∀ᶠ r : ℕ in atTop, L.perCopy A lam r ≤ lam * L.output + ε := by
  have hw := (tendsto_const_nhds (x := (m : ℝ)*(lam/2*log 2))).div_atTop
    (powers_tendsto L.records_pos)
  filter_upwards [L.asymptotic lam (half_pos he)] with A h
  obtain ⟨ha,hs,ht,h₁⟩ := h
  refine ⟨ha,hs,ht,?_⟩
  filter_upwards [eventually_gt_atTop 0,h₁,hw.eventually_lt_const (half_pos he)] with r hr h₂ h₃
  have hn : 0 < ((L.records*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos L.records_pos hr
  rw [perCopy,efficient_eq,add_div,sub_div,mul_div_cancel_left₀ _ hn.ne']
  unfold load at h₂
  linarith

/-- This uses only an unbounded sequence of valid copy multiplicities
at each sufficiently large radius, with the actual finite charges. -/
theorem efficient_average (p : Fin L.records → ℝ) (P lam : ℝ)
    (gross_comparison : ∀ᶠ A : ℝ in atTop, 0 < A → (∀ j, |(L.z j).1| ≤ A/2) →
      (∀ i, |(L.t i).1| ≤ (i.val+2)*A) → ∃ᶠ r : ℕ in atTop,
      ∑ j, p (L.reference r j) ≤ ((L.records*r : ℕ) : ℝ)*P +
        L.efficient A lam (L.records*r) (typeSize (Fin L.records) r)) :
    (∑ i, p i) / L.records ≤ P + lam*L.output := by
  by_contra! h
  have he := half_pos (sub_pos.mpr h)
  obtain ⟨A,valid,hA,hs,ht,h₁⟩ := (gross_comparison.and (L.efficient_asymptotic lam he)).exists
  obtain ⟨r,h₃,hr,h₂⟩ := ((valid hA hs ht).and_eventually ((eventually_gt_atTop 0).and h₁)).exists
  rw [L.ordered_sum] at h₃
  have hn : 0 < ((L.records*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos L.records_pos hr
  have h₄ : (∑ i, p i) / L.records ≤ P + L.perCopy A lam r := by
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add,perCopy,mul_div_cancel₀ _ hn.ne']
    exact h₃
  linarith

end PhasePrices.Plane.Layout
