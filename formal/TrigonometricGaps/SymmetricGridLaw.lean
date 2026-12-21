import TrigonometricGaps.AngularBand
import TrigonometricGaps.SymmetricGridRoots

/-!
# Localization and the Fourier transform on the symmetric grid

The test is in the coordinate L(x-c), while the dual problem uses
frequencies in turns on the original real line. The Fourier identity
uses a positive wave based at the left endpoint, preserving node order.
-/

noncomputable section

open Real Set MeasureTheory

namespace TrigonometricGaps.SymmetricGrid

variable {m : ℕ} {a : Fin m → ℝ} {L c : ℝ} {μ : Measure ℝ}

/-- The original coordinate of a contact. -/
def point (m : ℕ) (L c : ℝ) (l : Fin (m + 1)) : ℝ :=
  c - (m : ℝ) / L / 2 + (l.val : ℝ) / L

theorem scaled_point (hL : 0 < L) (l : Fin (m + 1)) :
    L * (point m L c l - c) = (l.val : ℝ) - (m : ℝ) / 2 := by
  unfold point
  field_simp
  ring

theorem point_mem (hL : 0 < L) (l : Fin (m + 1)) :
    point m L c l ∈ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) := by
  have hl : (l.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ l.isLt
  unfold point
  exact ⟨le_add_of_nonneg_right (by positivity), by
    linarith [div_le_div_of_nonneg_right hl hL.le]⟩

theorem point_injective (hL : 0 < L) : Function.Injective (point m L c) := by
  intro i j he
  unfold point at he
  exact Fin.ext (Nat.cast_injective ((div_left_inj' hL.ne').mp (add_left_cancel he)))

/-- The finite measure for any proposed nonnegative masses. -/
def atomic (L c : ℝ) (w : Fin (m + 1) → ℝ) : Measure ℝ :=
  ∑ l, ENNReal.ofReal (w l) • Measure.dirac (point m L c l)

/-- Point masses extracted from an arbitrary law. -/
def masses (m : ℕ) (L c : ℝ) (μ : Measure ℝ) (l : Fin (m + 1)) : ℝ :=
  μ.real {point m L c l}

theorem atomic_mass {w : Fin (m + 1) → ℝ} (hw : ∀ l, 0 ≤ w l) :
    atomic L c w univ = ENNReal.ofReal (∑ l, w l) := by
  rw [atomic, Measure.finset_sum_apply, ENNReal.ofReal_sum_of_nonneg (fun l _ => hw l)]
  simp [Measure.smul_apply]

theorem atomic_carried (hL : 0 < L) (w : Fin (m + 1) → ℝ) :
    (atomic L c w).support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  unfold atomic
  refine ae_finsetSum_measure_iff.mpr fun l _ => ?_
  apply Measure.ae_smul_measure
  exact (ae_dirac_iff (p := fun x => x ∈ Icc (c - (m : ℝ) / L / 2)
    (c + (m : ℝ) / L / 2)) measurableSet_Icc).mpr (point_mem hL l)

private theorem point_wave (t : ℝ) (l : Fin (m + 1)) :
    Exchange.wave t (Angular.radians (c - (m : ℝ) / L / 2) (point m L c l)) =
      phase L t ^ l.val := by
  unfold Exchange.wave Exchange.pole Angular.radians point phase Mellin.root
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Translate to the left endpoint and conjugate the negative Fourier
convention. No symmetry of the masses or of the measure is assumed. -/
theorem atomic_fourier_iff {w : Fin (m + 1) → ℝ} (hw : ∀ l, 0 ≤ w l) (t : ℝ) :
    Dual.fourier (atomic L c w) t = 0 ↔ (massPoly w).eval (phase L t) = 0 := by
  rw [← Angular.integral_wave_zero_iff _ _ (c - (m : ℝ) / L / 2), massPoly_eval]
  suffices he : (∫ x, Exchange.wave t (Angular.radians (c - (m : ℝ) / L / 2) x)
      ∂atomic L c w) = ∑ l, (w l : ℂ) * phase L t ^ l.val by rw [he]
  unfold atomic
  rw [integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw l), integral_dirac, point_wave]
    exact Complex.real_smul
  · intro l _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The analytic input, in the scaled variable of the test polynomial.
The real part need only have its zeros among the candidate contacts. -/
def Contact (L : ℝ) (a : Fin m → ℝ) : Prop :=
  ∃ Q, Exchange.Band (range (fun i => 2 * π * a i / L)) Q ∧
    (∀ x ∈ Icc (-(m : ℝ) / 2) ((m : ℝ) / 2), 0 ≤ (Q x).re) ∧
    ∀ x ∈ Icc (-(m : ℝ) / 2) ((m : ℝ) / 2), (Q x).re = 0 →
      ∃ l : Fin (m + 1), x = (l.val : ℝ) - (m : ℝ) / 2

theorem scale_band (hL : 0 < L) {Q : ℝ → ℂ}
    (hQ : Exchange.Band (range (fun i => 2 * π * a i / L)) Q) :
    Exchange.Band (range a) (fun x => Q (x * L / (2 * π))) := by
  induction hQ with
  | zero => exact .zero
  | term t d ht =>
    have ht' : |t * L / (2 * π)| ∈ range a := by
      obtain ⟨i, hi⟩ := ht
      refine ⟨i, ?_⟩
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by positivity : 0 < 2 * π), ← hi]
      field_simp
    have hw (x : ℝ) : Exchange.wave t (x * L / (2 * π)) =
        Exchange.wave (t * L / (2 * π)) x := by
      unfold Exchange.wave Exchange.pole
      congr 1
      push_cast
      ring
    simp_rw [hw]
    exact .term _ _ ht'
  | add _ _ hf hg => exact hf.add hg

theorem scaled_mem (hL : 0 < L) {x : ℝ}
    (hx : x ∈ Icc (-((m : ℝ) / L * π)) ((m : ℝ) / L * π)) :
    x * L / (2 * π) ∈ Icc (-(m : ℝ) / 2) ((m : ℝ) / 2) := by
  have hπ : 0 < 2 * π := by positivity
  have he : ((m : ℝ) / L * π) * L = m * π := by field_simp
  constructor
  · rw [le_div_iff₀ hπ]
    have ht := mul_le_mul_of_nonneg_right hx.1 hL.le
    rw [neg_mul, he] at ht
    linarith
  · rw [div_le_iff₀ hπ]
    have ht := mul_le_mul_of_nonneg_right hx.2 hL.le
    rw [he] at ht
    linarith

/-- Integrating the test forces any dual law onto the finite grid. -/
theorem Contact.ae_nodes (hQ : Contact L a) (hL : 0 < L) [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) :
    ∀ᵐ x ∂μ, ∃ l : Fin (m + 1), x = point m L c l := by
  obtain ⟨Q, hband, hn, hnode⟩ := hQ
  have hsup' : μ.support ⊆ Icc (c - (m : ℝ) / L * π / π / 2)
      (c + (m : ℝ) / L * π / π / 2) := by
    rwa [mul_div_cancel_right₀ _ pi_pos.ne']
  have hz' : ∀ t ∈ range a, Dual.fourier μ t = 0 := by
    rintro _ ⟨i, rfl⟩
    exact hz i
  have hzero := Angular.band_contact (scale_band hL hband)
    (fun _ hx => hn _ (scaled_mem hL hx)) hsup' hz'
  have hmem : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [hmem, hzero] with x hx he
  obtain ⟨l, hl⟩ := hnode _ (scaled_mem hL (Angular.radians_mem (hsup' hx))) he
  refine ⟨l, ?_⟩
  have hx' : L * (x - c) = L * (point m L c l - c) := by
    rw [scaled_point hL, ← hl, Angular.radians]
    field_simp
  exact sub_left_inj.mp (mul_left_cancel₀ hL.ne' hx')

theorem Contact.decompose (hQ : Contact L a) (hL : 0 < L) [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) :
    μ = atomic L c (masses m L c μ) := by
  let e : Fin (m + 1) ↪ ℝ := ⟨point m L c, point_injective hL⟩
  have hmem : ∀ᵐ x ∂μ, x ∈ Finset.univ.map e := by
    filter_upwards [hQ.ae_nodes hL hsup hz] with x hx
    obtain ⟨l, hl⟩ := hx
    exact Finset.mem_map.mpr ⟨l, Finset.mem_univ l, hl.symm⟩
  have hdecomp := Measure.ae_mem_finset_iff.mp hmem
  rw [Finset.sum_map] at hdecomp
  unfold atomic masses
  simp_rw [ofReal_measureReal (measure_ne_top μ _)]
  exact hdecomp

/-- The polynomial of the actual singleton masses is forced even when
the original dual law has no assumed form. -/
theorem Contact.massPoly_eq (hQ : Contact L a) (hL : 0 < L) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) :
    massPoly (masses m L c μ) = polynomial L a := by
  have hμ := hQ.decompose hL hsup hz
  have hw : ∀ l, 0 ≤ masses m L c μ l := fun _ => measureReal_nonneg
  apply SymmetricGrid.massPoly_eq hL ha hp hu
  · have hmass : atomic L c (masses m L c μ) univ = 1 := by rw [← hμ, measure_univ]
    rwa [atomic_mass hw, ENNReal.ofReal_eq_one] at hmass
  · intro i
    apply (atomic_fourier_iff (L := L) (c := c) hw _).mp
    rw [← hμ]
    exact hz i

theorem Contact.eq_atomic (hQ : Contact L a) (hL : 0 < L) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) :
    μ = atomic L c (weights L a) :=
  (hQ.decompose hL hsup hz).trans (congrArg (atomic L c)
    (eq_weights_of_massPoly (hQ.massPoly_eq hL ha hp hu hsup hz)))

theorem Contact.good (hQ : Contact L a) (hL : 0 < L) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) : Good L a :=
  good_of_massPoly (fun _ => measureReal_nonneg) (hQ.massPoly_eq hL ha hp hu hsup hz)

/-- Every admissible centre gives the same weights. -/
theorem Good.dual (hg : Good L a) (hL : 0 < L) (hp : ∀ i, 0 < a i)
    (hu : ∀ i, a i < L) (c : ℝ) :
    IsProbabilityMeasure (atomic L c (weights L a)) ∧
      (atomic L c (weights L a)).support ⊆
        Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) ∧
      ∀ i, Dual.fourier (atomic L c (weights L a)) (a i) = 0 := by
  refine ⟨⟨?_⟩, atomic_carried hL _, ?_⟩
  · rw [atomic_mass hg.weights_nonneg, hg.sum_weights hL hp hu, ENNReal.ofReal_one]
  · intro i
    rw [atomic_fourier_iff hg.weights_nonneg, hg.massPoly_weights hL hp hu]
    exact polynomial_root hL hp hu i

private theorem mem_support_of_pos {l : Fin (m + 1)}
    (hw : 0 < masses m L c μ l) : point m L c l ∈ μ.support := by
  by_contra hmiss
  have hz : μ {point m L c l} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hmiss) Measure.measure_compl_support
  simp [masses, measureReal_def, hz] at hw

/-- Both endpoints belong to the support even when interior grid masses vanish. -/
theorem Contact.endpoints (hQ : Contact L a) (hL : 0 < L) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) [IsProbabilityMeasure μ]
    (hsup : μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2))
    (hz : ∀ i, Dual.fourier μ (a i) = 0) :
    c - (m : ℝ) / L / 2 ∈ μ.support ∧ c + (m : ℝ) / L / 2 ∈ μ.support := by
  have h := endpoints_pos hL hp hu (fun _ => measureReal_nonneg)
    (hQ.massPoly_eq hL ha hp hu hsup hz)
  constructor
  · simpa [point] using mem_support_of_pos h.1
  · have he : point m L c (Fin.last m) = c + (m : ℝ) / L / 2 := by
      unfold point
      rw [Fin.val_last]
      ring
    rw [← he]
    exact mem_support_of_pos h.2

end TrigonometricGaps.SymmetricGrid
