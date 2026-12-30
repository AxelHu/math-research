module

public import PriceProfile.Prices

/-!
# Recovering an even cyclic profile by simultaneous transfers

The central identity `Mixed.gaps` integrates a mixed derivative over
the consecutive gaps of a lifted cyclic configuration. In
`Mixed.volume_eq` the domain is the separation event for all labeled
cuts in one turn, with the factorial absorbed by the density.
`Mixed.recover` integrates the actual alternating payoff. Its two
factors of two come respectively from the two surviving corners and
the two surviving transfers. All other numbers of cuts give zero by
`other_order`. Finally, `Mixed.recover_prices` evaluates a difference
of two entire series of such prices on the fixed input.

The payoff can be a difference of two local prices. Its only required
properties are stated on assignments of legs to slots. In particular,
no assumption of positivity of the mixed derivative is made.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open MeasureTheory

variable {n : ℕ} {τ : ℝ}
variable {F G : FieldOn (Fin (n+1))} {x : Point (Fin (n+1))}

/-- Divide by four times the payoff of the ordered assignment to
recover the input profile, including its values at collisions. -/
theorem Mixed.recover (h : Mixed (List.finRange (n+1)) F G) (hm : Even (n+1))
    (hp : PeriodicIn τ F) (hz : Vanishes F)
    (hs : ∀ (π : Equiv.Perm (Fin (n+1))) y, F (y ∘ π) = F y)
    (hG : Continuous G) (hx : Monotone x) (hw : x (Fin.last n) ≤ x 0+τ)
    {g : (Fin (n+1) → Fin (n+1)) → ℝ}
    (hg : AdjacentZero g) (hr : g (fun i => i+1) = g id) (hne : g id ≠ 0) :
    (4 * g id)⁻¹ * weightedResponse τ g x G = F x := by
  let D := fun z => ((n+1).factorial : ℝ)⁻¹ * G z
  let E := eachGap x (right τ x)
  have he : Set.EqOn (fun z => response g x z * D z)
      (fun z => 2 * g id * E.indicator D z) (cube (n+1) (x 0) (x 0+τ)) := by
    intro z hmem
    change response g x z * D z = 2 * g id * E.indicator D z
    rw [response_same g hm hg hr hx hmem]
    by_cases he : z ∈ E
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
    rw [Set.indicator_of_notMem he,Set.indicator_of_notMem he,zero_mul,mul_zero]
  have hsub : E ⊆ cube (n+1) (x 0) (x 0+τ) :=
    eachGap_subset_cube (gaps_disjoint hx τ) (gaps_inside hx hw)
  have hvalue : (∫ z in E, D z) = 2 * F x := h.volume_eq hm hp hz hs hG hx hw
  have hmeas : MeasurableSet E := measurable_eachGap _ _
  rw [weightedResponse,setIntegral_congr_fun (measurable_cube _ _ _) he,
    integral_const_mul,setIntegral_indicator hmeas,Set.inter_eq_right.mpr hsub,hvalue]
  rw [show 2 * g id * (2 * F x) = 4 * g id * F x by ring,
    inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) hne)]

/-- The two prices can be integrated and summed separately. For a
fixed input, the prices need only agree on adjacent collisions at
strictly lower orders and at the target order. No restriction on the
higher-order payoffs is needed. -/
theorem Mixed.recover_prices (h : Mixed (List.finRange (n+1)) F G) (hm : Even (n+1))
    (hp : PeriodicIn τ F) (hz : Vanishes F)
    (hs : ∀ (π : Equiv.Perm (Fin (n+1))) y, F (y ∘ π) = F y)
    (hx : Monotone x) (hw : x (Fin.last n) ≤ x 0+τ)
    (g₁ g₀ : ∀ k : ℕ, (Fin (n+1) → Fin (k+1)) → ℝ)
    (D : ∀ k : ℕ, FieldOn (Fin (k+1))) (hD : ∀ k, Continuous (D k))
    (ht : D n = G) (c : ℕ → ℝ)
    (hg : ∀ k ≤ n, AdjacentZero (fun p => g₁ k p - g₀ k p))
    (hr : g₁ n (fun i => i+1) - g₀ n (fun i => i+1) = g₁ n id - g₀ n id)
    (hne : g₁ n id - g₀ n id ≠ 0)
    (hc : c n = (4 * (g₁ n id - g₀ n id))⁻¹) :
    (∑' k, c k * weightedResponse τ (g₁ k) x (D k)) -
      (∑' k, c k * weightedResponse τ (g₀ k) x (D k)) = F x := by
  rw [← (summable_responses τ c g₁ x D).tsum_sub (summable_responses τ c g₀ x D)]
  simp only [← mul_sub,weightedResponse_sub _ _ _ (hD _)]
  rw [tsum_eq_single n]
  · rw [hc,ht]
    exact h.recover hm hp hz hs (ht ▸ hD n) hx hw (hg n le_rfl) hr hne
  intro k hk
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · rw [other_order hk.symm _ (hg k hlt.le) hx,mul_zero]
  simp only [weightedResponse,response_too_many _ hlt,zero_mul,integral_zero,mul_zero]

end PhasePrices.Profile
