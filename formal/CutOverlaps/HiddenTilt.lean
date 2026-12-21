import CutOverlaps.HiddenHistory

/-! The entropy price of reading one non-predictable label is paid
once per lag, even on a filtration with null cells. -/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical
namespace CutOverlaps.Dictionary.History
open Packet Ledger

variable {F I : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (U : F → I)


variable {s : ℕ} {D : ℕ → Cells F}

def hiddenTilt (g : I → ℕ → F → ℝ) (v : ℝ) (i : I) (t : ℕ) (x : F) :=
  v*g i t x - (exp v-1)*mix P D (g i) t x

theorem hidden_tilted {g : I → ℕ → F → ℝ}
    (unit : ∀ i t x, 0 ≤ g i t x ∧ g i t x ≤ 1) (v : ℝ) (i : I) :
    localBound P D (hiddenTilt P (D := D) g v i) := by
  intro n x
  let C := (D n).atPoint x
  by_cases live : 0 < P.real C
  · let V := (exp v-1)*mix P D (g i) n x
    have eq : Set.EqOn (fun y => exp (hiddenTilt P (D := D) g v i n y))
        (fun y => exp (v*g i n y) / exp V) C := by
      intro y hy
      simp only [hiddenTilt,exp_sub,V,mix,Ledger.stable P hy]
    have h : (∫ y in C, exp (v*g i n y) ∂P) ≤ ∫ y in C, 1 + (exp v-1)*g i n y ∂P :=
      setIntegral_mono_on Integrable.of_finite Integrable.of_finite ((D n).meas x)
        fun y _ => chord (unit i n y).1 (unit i n y).2 v
    rw [setIntegral_congr_fun ((D n).meas _) eq,integral_div,div_le_iff₀ (exp_pos _)]
    refine h.trans ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite,setIntegral_const,
      smul_eq_mul,mul_one,integral_const_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp V)
      (show 0 ≤ P.real C from measureReal_nonneg))
    unfold V mix avg
    rw [Kernel.mean P _ live]
    change P.real C + _ = P.real C * ((exp v-1)*((∫ y in C, g i n y ∂P)/P.real C)+1)
    field_simp
    ring
  have z : P C = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (not_lt.mp live) measureReal_nonneg)
  rw [Measure.restrict_eq_zero.mpr z,integral_zero_measure]
  exact measureReal_nonneg

def selectTest (g : I → ℕ → F → ℝ) (t : ℕ) (x : F) := g (U x) t x
def selectMean (D : ℕ → Cells F) (g : I → ℕ → F → ℝ) (t : ℕ) (x : F) :=
  mix P D (g (U x)) t x

theorem hidden {g : I → ℕ → F → ℝ} {K : ℝ}
    (nest : ∀ t u, t ≤ u → (D u).refines (D t)) (hs : 0 < s) (one : 1 ≤ K)
    (bounded : ∀ i t x, 0 ≤ g i t x ∧ g i t x ≤ K)
    (seen : ∀ i, adapted (g i) D (s := s)) (T : ℕ) :
    |total P T (selectTest U g) - total P T (selectMean P U D g)| ≤
      T+K^2*(s*(log 2 * price P U)) := by
  have pos := zero_lt_one.trans_le one
  let f (i : I) (t : ℕ) (x : F) := K⁻¹*g i t x
  have unit (i t x) : 0 ≤ f i t x ∧ f i t x ≤ 1 :=
    ⟨mul_nonneg (inv_pos.mpr pos).le (bounded i t x).1,
      (inv_mul_le_iff₀ pos).mpr (by simpa using (bounded i t x).2)⟩
  have e (t x) : mix P D (f (U x)) t x = K⁻¹*selectMean P U D g t x :=
    Ledger.avg_scale P (D t) x _ _
  have cap (t x) : 0 ≤ K⁻¹*selectMean P U D g t x ∧
      K⁻¹*selectMean P U D g t x ≤ 1 := by
    rw [←e,mix,sample_eq]
    refine ⟨integral_nonneg (fun _ => (unit _ _ _).1), ?_⟩
    refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite
      (g := fun _ => 1) fun _ => (unit _ _ _).2) ?_
    rw [integral_const,probReal_univ,one_smul]
  apply rescale one
  · rw [←scale]
    exact sum_nonneg fun t _ => integral_nonneg fun x => (cap t x).1
  · rw [←scale]
    exact (Ledger.bound P T (fun t _ x => (cap t x).2)).trans_eq (mul_one _)
  intro v
  have future (i) : adapted (hiddenTilt P (D := D) f v i) D (s := s) := by
    intro t x y hy
    have h := nest t (t+s) (Nat.le_add_right _ _) x hy
    simp only [hiddenTilt,mix,Ledger.stable P h]
    simp only [f,seen i t x y hy]
  have a := hidden_charge P U hs nest future (hidden_tilted P unit v) T
  simp only [hiddenTilt,e,Ledger.sub,Ledger.scale] at a
  rw [←scale P T K⁻¹ (selectTest U g)]
  exact sub_le_iff_le_add'.mp a

end CutOverlaps.Dictionary.History
