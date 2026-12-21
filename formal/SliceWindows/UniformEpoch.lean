import SliceWindows.Sparse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# A common full-measure bound for all endpoints and lengths in an epoch

The only probabilistic input is an exponentially small expectation at each
individual start and length. No independence or tail assumption is used.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace SliceWindows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_summable_of_summable_mean {ι : Type*} [Countable ι]
    {f : ι → Ω → ℝ} (hi : ∀ j, Integrable (f j) μ)
    (hn : ∀ j x, 0 ≤ f j x)
    (hs : Summable fun j => ∫ x, f j x ∂μ) :
    ∀ᵐ x ∂μ, Summable (fun j => f j x) := by
  have hm : ∀ j, AEMeasurable (fun x => ENNReal.ofReal (f j x)) μ :=
    fun j => (hi j).aemeasurable.ennreal_ofReal
  have he (j : ι) : ∫⁻ x, ENNReal.ofReal (f j x) ∂μ =
      ENNReal.ofReal (∫ x, f j x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (hn j))).symm
  have hft : (∫⁻ x, ∑' j, ENNReal.ofReal (f j x) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hm, funext he,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hn j)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hft] with x hx
  let g : ι → ℝ≥0 := fun j => ⟨f j x, hn j x⟩
  change Summable (fun j => (g j : ℝ))
  rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
  simpa [g, ENNReal.ofReal_eq_coe_nnreal (hn _ _)] using hx.ne

/-- The additive offset in the second coordinate ranges over every length
at least the epoch minimum. -/
def epochTotal (b : ℕ → ℕ) (X : ℕ → ℕ → Ω → ℝ) (z : ℕ × ℕ) (x : Ω) : ℝ :=
  (∑ i ∈ range (2^(z.1+1)), X i (b z.1 + z.2) x) / (2 : ℝ) ^ z.1

variable {b : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ} {a C : ℝ}

theorem Admissible.ae_epochTotal (hb : Admissible b)
    (hi : ∀ i l, Integrable (X i l) μ) (hn : ∀ i l x, 0 ≤ X i l x)
    (ha : 0 < a)
    (hm : ∀ i l, ∫ x, X i l x ∂μ ≤ C * Real.exp (-a*l)) :
    ∀ᵐ x ∂μ, Summable fun z => epochTotal b X z x := by
  have hi' : ∀ z, Integrable (epochTotal b X z) μ := by
    intro z
    apply Integrable.div_const
    apply integrable_finset_sum
    exact fun i _ => hi i _
  have hn' : ∀ z x, 0 ≤ epochTotal b X z x :=
    fun z x => div_nonneg (sum_nonneg fun i _ => hn i _ x) (by positivity)
  apply ae_summable_of_summable_mean hi' hn'
  have hd : Summable fun l : ℕ => Real.exp (-a) ^ l :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hs := ((hb a ha).mul_of_nonneg hd (fun _ => (Real.exp_pos _).le)
    (fun _ => by dsimp; positivity)).mul_left (2*C)
  apply Summable.of_nonneg_of_le (fun z => integral_nonneg (hn' z)) _ hs
  rintro ⟨j,d⟩
  simp only [epochTotal, integral_div, integral_finset_sum _ (fun i _ => hi i _)]
  calc
    _ ≤ (∑ _i ∈ range (2^(j+1)), C * Real.exp (-a * (b j + d : ℕ))) / (2:ℝ)^j :=
      div_le_div_of_nonneg_right (sum_le_sum fun i _ => hm i _) (by positivity)
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_add, Real.exp_add]
      rw [← Real.exp_nat_mul]
      rw [show (d : ℝ) * -a = -a * d by ring]
      field_simp

omit [MeasurableSpace Ω] in
theorem epoch_uniform {x : Ω}
    (hn : ∀ i l, 0 ≤ X i l x)
    (hs : Summable fun z => epochTotal b X z x) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ n : ℕ, 2 ^ j ≤ n →
      n < 2 ^ (j+1) → ∀ l ≥ b j, ∀ s : Finset ℕ, s ⊆ range n →
      (∑ i ∈ s, X i l x) / n < ε := by
  intro ε hε
  have ht : ∀ᶠ z in cofinite, epochTotal b X z x < ε :=
    (tendsto_order.1 hs.tendsto_cofinite_zero).2 ε hε
  obtain ⟨J,hJ⟩ := ((mem_cofinite.mp ht).image Prod.fst).bddAbove
  refine ⟨J+1, ?_⟩
  intro j hj n hn0 hn1 l hl s hsub
  have ht' : epochTotal b X (j,l-b j) x < ε := by
    by_contra h
    have h' : j ≤ J := hJ ⟨(j,l-b j),h,rfl⟩
    omega
  simp only [epochTotal, Nat.add_sub_of_le hl] at ht'
  have hle : s ⊆ range (2^(j+1)) :=
    fun i hi => mem_range.mpr (lt_trans (mem_range.mp (hsub hi)) hn1)
  apply lt_of_le_of_lt _ ht'
  apply div_le_div₀ _ _ _ _
  · exact sum_nonneg fun i _ => hn i l
  · exact sum_le_sum_of_subset_of_nonneg hle fun i _ _ => hn i l
  · positivity
  · exact_mod_cast hn0

/-- One exceptional set handles all endpoints in the epoch, every longer
window, and any choice of retained starts, including choices made afterwards. -/
theorem Admissible.ae_uniform (hb : Admissible b)
    (hi : ∀ i l, Integrable (X i l) μ) (hn : ∀ i l x, 0 ≤ X i l x)
    (ha : 0 < a)
    (hm : ∀ i l, ∫ x, X i l x ∂μ ≤ C * Real.exp (-a*l)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ n : ℕ, 2 ^ j ≤ n →
      n < 2 ^ (j+1) → ∀ l ≥ b j, ∀ s : Finset ℕ, s ⊆ range n →
      (∑ i ∈ s, X i l x) / n < ε := by
  filter_upwards [hb.ae_epochTotal hi hn ha hm] with x hx
  exact epoch_uniform (fun i l => hn i l x) hx

end SliceWindows
