import SpectralSampling.Phases

/-!
# The defect of a shift and its spectral head and tail

The conditional projection estimate is supplied as an explicit hypothesis
after squaring.  The displacement itself uses the full infinite spectrum.
-/

namespace SpectralSampling
noncomputable section
open Real

variable (w θ : ℕ → ℝ) (r : ℕ)

def tail (m : ℕ) : ℝ := 1 - ∑ i ∈ Finset.range m, w i

def term (i : ℕ) : ℝ := w i * ‖unitPhase ((r:ℝ) * θ i) - 1‖^2

def defect : ℝ := ∑' i, term w θ r i

def boundedCoefficients : Prop :=
  ∀ s : ℕ, 0 < s → ∀ i : ℕ, term w θ s i ≤ (defect w θ s)^2

variable {w θ r}

theorem term_nonneg (hw : ∀ i, 0 ≤ w i) (i : ℕ) : 0 ≤ term w θ r i :=
  mul_nonneg (hw i) (sq_nonneg _)

theorem term_upper (hw : ∀ i, 0 ≤ w i) (i : ℕ) :
    term w θ r i ≤ 4*w i := by
  have he (a : ℝ) : ‖unitPhase a‖ = 1 := by
    unfold unitPhase
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h : ‖unitPhase ((r:ℝ) * θ i) - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [he, norm_one]
    norm_num
  rw [mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  nlinarith [norm_nonneg (unitPhase ((r:ℝ) * θ i) - 1)]

theorem defect_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ defect w θ r :=
  tsum_nonneg (term_nonneg hw)

theorem mass_prefix (hw : ∀ i, 0 ≤ w i) (ht : HasSum w 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, w i ≤ 1 := by
  have hs := ht.summable.sum_le_tsum (Finset.range m) (fun i _ => hw i)
  rwa [ht.tsum_eq] at hs

theorem defect_split (hw : ∀ i, 0 ≤ w i) (ht : HasSum w 1) (m : ℕ) :
    defect w θ r ≤ (∑ i ∈ Finset.range m, term w θ r i) + 4*tail w m := by
  have hs : Summable (term w θ r) :=
    Summable.of_nonneg_of_le (term_nonneg hw) (term_upper hw) (ht.mul_left 4).summable
  have hv := (ht.mul_left 4).sub hs.hasSum
  have h := hv.summable.sum_le_tsum (Finset.range m) (fun i _ =>
    sub_nonneg.mpr (term_upper (θ := θ) (r := r) hw i))
  rw [hv.tsum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold defect tail
  linarith

theorem quadratic_bound (hw : ∀ i, 0 ≤ w i) (ht : HasSum w 1)
    (hb : boundedCoefficients w θ) (hr : 0 < r) (m : ℕ) :
    defect w θ r ≤ (m:ℝ)*(defect w θ r)^2 + 4*tail w m := by
  apply (defect_split hw ht m).trans
  apply add_le_add_left
  calc
    _ ≤ ∑ _i ∈ Finset.range m, (defect w θ r)^2 :=
        Finset.sum_le_sum (fun i _ => hb r hr i)
    _ = _ := by simp

theorem short_shift (hw : ∀ i, 0 ≤ w i) (ht : HasSum w 1)
    (θ : ℕ → ℝ) {M : ℕ} (hM : 0 < M)
    (hsmall : (M:ℝ)*tail w M < 1/18) :
    ∃ r, 0 < r ∧ r ≤ periodBudget M ∧ defect w θ r ≤ 2/(3*M) := by
  obtain ⟨r,hr,hL,hphase⟩ := phase_return hM θ
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hs : 0 < √(M:ℝ) := sqrt_pos.mpr hMR
  refine ⟨r,hr,hL, (defect_split hw ht M).trans ?_⟩
  have he : (1/(4*√(M:ℝ)))^2 = 1/(16*M) := by
    rw [div_pow, mul_pow, sq_sqrt hMR.le]
    norm_num
  have hhead : (∑ i ∈ Finset.range M, term w θ r i) ≤ 1/(16*M) := by
    calc
      _ ≤ ∑ i ∈ Finset.range M, w i * (1/(4*√(M:ℝ)))^2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hphase i (Finset.mem_range.mp hi)) _) (hw i)
      _ ≤ _ := by
        rw [← Finset.sum_mul, he]
        exact mul_le_of_le_one_left (by positivity) (mass_prefix hw ht M)
  apply (add_le_add_left hhead _).trans
  field_simp
  linarith

end
end SpectralSampling
