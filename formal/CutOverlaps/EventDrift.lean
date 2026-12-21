import CutOverlaps.UniformDrift

/-! An event may depend arbitrarily on the number of summands.
Two units per summand suffice here because each summand is a
score for an arbitrarily long, fixed block. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Drift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {f : X → ℝ}

theorem total_integrable (h : MeasurePreserving T μ μ) (it : Integrable f μ) (k : ℕ) :
    Integrable (total T f k) μ := by
  induction k with
  | zero =>
    rw [show total T f 0 = fun _ => 0 by funext x; simp [total]]
    exact integrable_const _
  | succ n ih =>
    have e : total T f (n+1) = (total T f n) ∘ T + f :=
      funext fun x => step T f n x
    rw [e]
    exact (h.integrable_comp_of_integrable ih).add it

theorem event_lower (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (bounded : ∃ M, ∀ x, |f x| ≤ M) :
    ∃ K : ℕ, ∀ (B : Set X), MeasurableSet B → ∀ k : ℕ,
      μ.real B * k * ((∫ x, f x ∂μ) - 1) - K - k ≤ ∫ x in B, total T f k x ∂μ := by
  obtain ⟨M,bound⟩ := bounded
  let a := (∫ x, f x ∂μ) - 1
  let D := 1 + |a| + |M|
  have d : 0 < D := by unfold D; positivity
  obtain ⟨G,mG,price,K,all⟩ := uniform_lower h mf it
    (fun x => (le_abs_self _).trans (bound x)) (show a < _ from sub_lt_self _ zero_lt_one)
    (one_div_pos.mpr d)
  refine ⟨K,?_⟩
  intro B mB k
  have point (x : X) : k*a ≤ total T f k x + K + (k*D)*bit Gᶜ x := by
    by_cases hx : x ∈ G
    · exact (all x hx k).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (bit_nonneg _ _)))
    have eq : bit Gᶜ x = 1 := by simp [bit,hx]
    have low : (k:ℝ)*(-M) ≤ total T f k x := by
      simpa [total] using
        (Finset.sum_le_sum (s := Finset.range k)
          (f := fun _ => -M) (g := fun i => f (T^[i] x))
          (fun i _ => (abs_le.mp (bound (T^[i] x))).1))
    have gap : a + M ≤ D := by
      unfold D
      linarith only [le_abs_self a,le_abs_self M]
    rw [eq]
    linarith only [low,mul_le_mul_of_nonneg_left gap ((Nat.cast_nonneg k : (0:ℝ) ≤ k)),(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have ti := total_integrable h.toMeasurePreserving it k
  have bi := bit_integrable μ mG.compl
  have cmp := setIntegral_mono_on (integrable_const (k*a)).integrableOn
    ((ti.add (integrable_const (K:ℝ))).add (bi.const_mul (k*D))).integrableOn mB
    (fun x _ => point x)
  change (∫ _ in B, k*a ∂μ) ≤ ∫ x in B, total T f k x + K + (k*D)*bit Gᶜ x ∂μ at cmp
  rw [setIntegral_const,smul_eq_mul,integral_add (show IntegrableOn (fun x => total T f k x + (K:ℝ)) B μ
      from (ti.add (integrable_const _)).integrableOn) (bi.const_mul (k*D)).integrableOn,integral_add ti.integrableOn (integrable_const _).integrableOn,
    setIntegral_const,smul_eq_mul,integral_const_mul] at cmp
  have subset : (∫ x in B, bit Gᶜ x ∂μ) ≤ μ.real Gᶜ := by
    rw [←bit_mean μ mG.compl,←setIntegral_univ (μ := μ) (f := bit Gᶜ)]
    exact setIntegral_mono_set bi.integrableOn (ae_of_all _ (bit_nonneg _))
      (ae_of_all _ fun _ _ => trivial)
  have cost := mul_le_mul_of_nonneg_left ((le_div_iff₀ d).mp (subset.trans price))
    ((Nat.cast_nonneg k : (0:ℝ) ≤ k))
  have prob := measureReal_mono (μ := μ) (subset_univ B)
  rw [probReal_univ] at prob
  change μ.real B * k * a - K - k ≤ _
  linarith only [cmp,cost,mul_le_mul_of_nonneg_right prob ((Nat.cast_nonneg K : (0:ℝ) ≤ K))]

end CutOverlaps.Drift
