module

public import PriceProfile.Placement

/-!
# Linear combinations of prices on finite assignments

For fixed angles a payoff is a bounded measurable function of the cut
variables. Multiplying by an integrable signed density therefore gives
an integrable function even before taking a price difference. Orders
above the number of legs vanish separately for each price.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset MeasureTheory

variable {m n : ℕ} {τ : ℝ}

/-- A uniform bound on the underlying change of price is multiplied by
at most the number of choices of positions to transfer. -/
theorem contrast_bound {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (next : ι → ι) (g h : (σ → ι) → ℝ) (pos : σ → ι)
    {C : ℝ} (hb : ∀ p, |g p - h p| ≤ C) :
    |contrast next g pos - contrast next h pos| ≤ 2 ^ Fintype.card ι * C := by
  rw [contrast_sub,contrast,alternating]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ _A ∈ (univ : Finset ι).powerset, C) = 2 ^ Fintype.card ι * C := by
    rw [sum_const,card_powerset,card_univ,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (sum_le_sum fun A _ => ?_) he.le
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hb _

theorem measurable_placement (x : Point (Fin (m+1))) :
    Measurable (placement (n := n) x) := by
  refine Measurable.of_eval fun i => ?_
  simp only [placement,card_filter]
  refine (measurable_of_countable (Fin.ofNat (n+1))).comp ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

theorem measurable_response (g : (Fin (m+1) → Fin (n+1)) → ℝ)
    (x : Point (Fin (m+1))) : Measurable (response g x) :=
  (measurable_of_countable (contrast (fun i => i+1) g)).comp (measurable_placement x)

theorem integrable_response (g : (Fin (m+1) → Fin (n+1)) → ℝ) (x : Point (Fin (m+1)))
    {G : FieldOn (Fin (n+1))} {μ : Measure (Point (Fin (n+1)))} (hi : Integrable G μ) :
    Integrable (fun z => response g x z * (((n+1).factorial : ℝ)⁻¹ * G z)) μ := by
  obtain ⟨C,hC⟩ := Finite.exists_le fun p => ‖contrast (fun i => i+1) g p‖
  exact (hi.const_mul _).bdd_mul (measurable_response g x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hC (placement x z))

theorem measurable_cube (k : ℕ) (c d : ℝ) : MeasurableSet (cube k c d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

/-- Signed integral of the simultaneous-transfer response. -/
def weightedResponse (τ : ℝ) (g : (Fin (m+1) → Fin (n+1)) → ℝ)
    (x : Point (Fin (m+1))) (G : FieldOn (Fin (n+1))) : ℝ :=
  ∫ z in cube (n+1) (x 0) (x 0+τ), response g x z * (((n+1).factorial : ℝ)⁻¹ * G z)

/-- Pointwise cancellation for mismatched orders needs no smoothness. -/
theorem other_order (hne : m ≠ n) (g : (Fin (m+1) → Fin (n+1)) → ℝ)
    (hg : AdjacentZero g) {x : Point (Fin (m+1))} (hx : Monotone x)
    (G : FieldOn (Fin (n+1))) : weightedResponse τ g x G = 0 := by
  have he : Set.EqOn (fun z => response g x z * (((n+1).factorial : ℝ)⁻¹ * G z))
      (fun _ => 0) (cube (n+1) (x 0) (x 0+τ)) := by
    intro z hz
    change response g x z * _ = 0
    rcases lt_or_gt_of_ne hne with h | h
    · rw [response_too_many g h x z,zero_mul]
    rw [response_too_few g h hg hx hz,zero_mul]
  rw [weightedResponse,setIntegral_congr_fun (measurable_cube _ _ _) he]
  simp

theorem weightedResponse_sub (g h : (Fin (m+1) → Fin (n+1)) → ℝ)
    (x : Point (Fin (m+1))) {G : FieldOn (Fin (n+1))} (hG : Continuous G) :
    weightedResponse τ g x G - weightedResponse τ h x G =
      weightedResponse τ (fun p => g p - h p) x G := by
  have hi : IntegrableOn G (cube (n+1) (x 0) (x 0+τ)) := integrable_cube hG
  unfold weightedResponse
  rw [← integral_sub (integrable_response g x hi) (integrable_response h x hi)]
  simp only [response,← sub_mul,contrast_sub]

/-- For a fixed input this series has no nonzero term past the number
of legs. The coefficient and density at each order are arbitrary. -/
theorem summable_responses (τ : ℝ) (c : ℕ → ℝ)
    (g : ∀ n : ℕ, (Fin (m+1) → Fin (n+1)) → ℝ)
    (x : Point (Fin (m+1))) (D : ∀ n : ℕ, FieldOn (Fin (n+1))) :
    Summable (fun n => c n * weightedResponse τ (g n) x (D n)) := by
  apply summable_of_ne_finset_zero (s := range (m+1))
  intro n hn
  have hlt : m < n := not_lt.mp (mt mem_range.mpr hn)
  simp only [weightedResponse,response_too_many (g n) hlt,zero_mul,integral_zero,mul_zero]

end PhasePrices.Profile
