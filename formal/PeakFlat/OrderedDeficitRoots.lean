import PeakFlat.PolynomialDeficitRoot

/-! A positive polynomial lower bound for the smaller of two
deficits, and their individual upper root bounds, give both exact
limits. Ambient dimension supplies a common finite bound. -/
noncomputable section
namespace PeakFlat.OrderedDeficitRoots
open Filter Topology
open PeakFlat.PolynomialDeficitRoot PeakFlat.DeficitRootUpper

theorem bounded_deficit_root (f : ℕ→ℝ) {D : ℝ} (hD : 1≤D)
    (hF : ∀ n,0≤f n ∧ f n≤D) : IsBoundedUnder (·≤·) atTop (rootDeficit f) := by
  refine ⟨D,eventually_map.mpr (Eventually.of_forall (fun n=>?_ ))⟩
  have hN : 1≤((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hInv : ((n+1:ℕ):ℝ)⁻¹≤1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hN
  have H := Real.rpow_le_rpow (hF n).1 (hF n).2 (inv_nonneg.mpr (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ)))
  refine H.trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le hD hInv).trans_eq (Real.rpow_one _)

theorem ordered_root_exact (f g : ℕ→ℝ) {θ c D : ℝ} (hθ : 0<θ) (hc : 0<c) (hD : 1≤D)
    (hF : ∀ n,0≤f n ∧ f n≤g n ∧ g n≤D)
    (hUpF : limsup (rootDeficit f) atTop≤θ) (hUpG : limsup (rootDeficit g) atTop≤θ)
    (hLower : ∀ᶠ n : ℕ in atTop,c*θ^(n+1)/((n+1:ℕ):ℝ)≤f n) :
    Tendsto (rootDeficit f) atTop (𝓝 θ) ∧ Tendsto (rootDeficit g) atTop (𝓝 θ) := by
  exact ⟨root_exact_from_polynomial_lower f hθ hc
    (bounded_deficit_root f hD (fun n=>⟨(hF n).1,(hF n).2.1.trans (hF n).2.2⟩)) hUpF hLower,
    root_exact_from_polynomial_lower g hθ hc
    (bounded_deficit_root g hD (fun n=>⟨(hF n).1.trans (hF n).2.1,(hF n).2.2⟩)) hUpG
    (hLower.mono (fun n h=>h.trans (hF n).2.1))⟩

#print axioms ordered_root_exact
end PeakFlat.OrderedDeficitRoots
