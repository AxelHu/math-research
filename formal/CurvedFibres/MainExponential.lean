import CurvedFibres.HistoryCount

/-!
# Exponentially small average loss for the main factor

This is the main-factor conclusion of Section 3, from a single-scale source
estimate, a geometric expansion and a finite alphabet of revealed symbols.
The cut lengths, the history probabilities and the retained measures are
constructed in the proof.
-/

open Real MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal

namespace CurvedFibres

theorem mesh_loss {γ : ℝ} (n : ℕ) :
    mesh n ^ (-γ) = exp (γ * log 2 / 2 * n) * exp (γ * log 2 / 2 * n) := by
  rw [rpow_def_of_pos (mesh_pos n), mesh_exp, log_exp, ← exp_add]
  congr 1
  ring

theorem rate_slack {S k : ℝ} {q : ℕ} (h : k + q * log 2 ≤ S) :
    exp (-S) * exp k ≤ (1/2 : ℝ) ^ q := by
  change exp (-S) * exp k ≤ mesh q
  rw [← exp_add, mesh_exp, exp_le_exp]
  linarith

namespace Split

variable {H A Y I : Type*} [MeasurableSpace H] [MeasurableSpace A]
  [NormedAddCommGroup Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
  (M : Split H A Y) (Λ : Measure H) (P : Measure A)
  [IsProbabilityMeasure Λ] [IsProbabilityMeasure P]

/-- The main restriction is uniform on all balls down to mesh n. The
expected discarded mass tends to zero exponentially. S is the natural
logarithmic rate per dyadic level. -/
theorem main_exponential [Fintype I] [Nonempty I] (q : ℕ)
    (label : ℕ → H → I) (hlabel : M.Adapted label)
    {a S : ℝ} (ha : 0 < a) (ht : M.t ≤ exp (-a)) (hS : 0 < S)
    (hslack : historyRate (Fintype.card I) a + q * log 2 ≤ S)
    (hsource : Spatial ((Λ.prod P).map M.point) S)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      ∃ ν : H → Measure Y,
        Measurable ν ∧ (∀ h k, M.mainLaw P h = M.mainLaw P k → ν h = ν k) ∧
        (∀ h, ν h ≤ M.mainLaw P h) ∧
        (∫⁻ h, 1 - ν h univ ∂Λ) ≤ ENNReal.ofReal (C * exp (-c * n)) ∧
        ∀ h y r, mesh n ≤ r → r ≤ 1 →
          ν h (closedBall y r) ≤ ENNReal.ofReal
            (mesh n ^ (-γ) * (2 * r) ^ q) := by
  classical
  let K : ℝ := Fintype.card I
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := I)))
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let ε := γ * log 2 / 2
  have hε : 0 < ε := div_pos (mul_pos hγ (log_pos (by norm_num))) (by norm_num)
  haveI : IsProbabilityMeasure ((Λ.prod P).map M.point) :=
    Measure.isProbabilityMeasure_map M.measurable_point.aemeasurable
  obtain ⟨C,c,hC,hc,hbound⟩ :=
    hsource.simultaneous hS (M.enlargement * 2) hε
  refine ⟨(C + K) * (2 / min c ε + 1), min c ε / 2, by positivity, by positivity, ?_⟩
  intro n
  have hb := hbound n
  simp only [mul_assoc] at hb
  obtain ⟨ν, hmν, hiν, hν, hmass, hballs⟩ :=
    M.main_factor Λ P n q (fun u => histories I (depth a u))
      (fun u => history label (depth a u)) (depth a)
      (fun _ _ => history_mem label _) (fun _ _ => M.matches_history hlabel _)
      (fun u _ => depth_tail ha M.ht ht u)
      (exp_pos (ε * n)) (exp_pos (historyRate K a)) (exp_pos (-S)).le
      (exp_pos (ε * n)).le (rate_slack hslack) (fun u _ => histories_le ha hK u) hb
  refine ⟨ν, hmν, hiν, hν, hmass.trans ?_, ?_⟩
  · have hreal := ENNReal.ofReal_le_ofReal (absorb_two hc hε hC.le hK'.le n)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) + 1),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) + 1),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] at hreal
    simp only [Nat.cast_add, Nat.cast_one]
    exact hreal
  · intro h y r hn hr
    rw [mesh_loss]
    exact hballs h y r hn hr

end Split

end CurvedFibres
