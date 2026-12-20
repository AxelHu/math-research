import SpectralSampling.Lists

/-!
# The atomicity theorem for the infimum of actual squared errors

Each m takes its own infimum over lists of measurable L² eigenfunctions.
The proof does not require any of the infima to be attained.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

def bestSquared (μ : Measure ℝ) (m : ℕ) := ⨅ a : RawList μ, a.error m

def dyadicBest (μ : Measure ℝ) (j : ℕ) := (2:ℝ)^j * bestSquared μ (2^j)

variable {μ : Measure ℝ}

theorem best_nonneg (μ : Measure ℝ) (m : ℕ) : 0 ≤ bestSquared μ m :=
  le_ciInf (fun a => a.error_nonneg m)

theorem best_le (a : RawList μ) (m : ℕ) : bestSquared μ m ≤ a.error m := by
  refine ciInf_le (f := fun b : RawList μ => b.error m) ?_ a
  exact ⟨0,by rintro _ ⟨b,rfl⟩; exact b.error_nonneg m⟩

theorem best_antitone (μ : Measure ℝ) : Antitone (bestSquared μ) := by
  intro m n h
  refine le_ciInf (fun a => ?_)
  exact (best_le (a.truncate m) n).trans_eq (a.truncate_error h)

theorem best_condensation (μ : Measure ℝ) :
    Summable (dyadicBest μ) ↔ Summable (bestSquared μ) :=
  summable_condensed_iff_of_nonneg (best_nonneg μ)
    (fun _ _ _ h => best_antitone μ h)

theorem dyadic_near (h : MeasurePreserving twice μ μ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ → Waves μ, ∀ j, dyadicError A j ≤ dyadicBest μ j + ε * (1/2:ℝ)^j := by
  have hx (m : ℕ) : ∃ s : Waves μ,
      s.err unitPhase m < bestSquared μ m + ε * (1/4:ℝ)^m := by
    have hp : bestSquared μ m < bestSquared μ m + ε * (1/4:ℝ)^m :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt (f := fun b : RawList μ => b.error m) hp
    obtain ⟨s,hs⟩ := a.packet h m
    exact ⟨s,hs.trans_lt ha⟩
  choose A hA using hx
  refine ⟨A,fun j => ?_⟩
  have hb := mul_le_mul_of_nonneg_left (hA (2^j)).le (by positivity : (0:ℝ) ≤ 2^j)
  refine hb.trans ?_
  rw [mul_add]
  refine add_le_add_right ?_ _
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (Nat.lt_two_pow_self (n := j)).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow he.le) (by positivity : (0:ℝ) ≤ 2^j)) ?_
  rw [show (1/2:ℝ) = 2*(1/4) by norm_num, mul_pow]
  exact le_of_eq (by ring)

theorem summable_near {A : ℕ → Waves μ} {ε : ℝ}
    (hA : ∀ j, dyadicError A j ≤ dyadicBest μ j + ε * (1/2:ℝ)^j)
    (hs : Summable (dyadicBest μ)) : Summable (dyadicError A) :=
  Summable.of_nonneg_of_le (dyadicError_nonneg A) hA
    (hs.add ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)).mul_left ε))

variable [IsFiniteMeasure μ]

/-- Atomicity with no assumptions on the choices of approximants. -/
theorem best_squared_atomic (h : MeasurePreserving twice μ μ)
    (hs : Summable (bestSquared μ)) : ∀ᵐ x ∂μ, ∃ a : ℚ, x = (a:ℝ) := by
  obtain ⟨A,hA⟩ := dyadic_near h (by norm_num : (0:ℝ) < 1)
  exact dictionary_atomic A (summable_near hA ((best_condensation μ).mpr hs))

/-- Quantitative period control with the exact infima at the dyadic indices. -/
theorem best_squared_mass (h : MeasurePreserving twice μ μ) (hs : Summable (bestSquared μ))
    (J : ℕ) : μ (beyond J) ≤ ENNReal.ofReal
      (18 * ∑' i : ℕ, dyadicBest μ (i+J)) := by
  have hd := (best_condensation μ).mpr hs
  have ht := (summable_nat_add_iff J).mpr hd
  have hnn (j : ℕ) : 0 ≤ dyadicBest μ j :=
    mul_nonneg (by positivity) (best_nonneg μ _)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
    (mul_nonneg (by norm_num) (tsum_nonneg (fun i => hnn (i+J))))).mpr
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/36
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA⟩ := dyadic_near h he
  have ha := summable_near hA hd
  have hm := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
    (mul_nonneg (by norm_num) (tsum_nonneg (fun i => dyadicError_nonneg A (i+J))))).mp
    (dictionary_mass A ha J)
  have hg := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)
  have hu := ((summable_nat_add_iff J).mpr ha).tsum_le_tsum
    (fun i => (hA (i+J)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_add_right i J)) he.le) _)) (ht.add (hg.mul_left ε))
  rw [ht.tsum_add (hg.mul_left ε), hg.tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)] at hu
  norm_num at hu
  unfold ε at hu
  linarith

end
end SpectralSampling
