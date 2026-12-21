import TrigonometricGaps.AngularBand

/-!
# The terminal band and the dual law in turns

A nonnegative test polynomial localizes every dual law to the finite angular
grid. The masses at these points satisfy exactly the original grid equations.
-/

noncomputable section

open Real Set MeasureTheory

namespace TrigonometricGaps.Angular

variable {ι : Type*} {N k : ℕ} {freq : ι → ℝ}

/-- A grid point in turns, with the left endpoint indexed by zero. -/
def point (N k : ℕ) (c : ℝ) (l : Fin (N - k + 1)) : ℝ :=
  c - Grid.radius N k / π / 2 + (l.val : ℝ) / Grid.len N k

theorem radians_point (c : ℝ) (l : Fin (N - k + 1)) :
    radians c (point N k c l) = Grid.node N k l.val := by
  have h : 0 < (Grid.len N k : ℝ) := by exact_mod_cast Grid.len_pos N k
  unfold radians point Grid.node
  field_simp
  ring

theorem point_mem (c : ℝ) (l : Fin (N - k + 1)) :
    point N k c l ∈ Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2) := by
  have h : 0 < (Grid.len N k : ℝ) := by exact_mod_cast Grid.len_pos N k
  have hr : Grid.radius N k / π = ((N - k : ℕ) : ℝ) / Grid.len N k := by
    unfold Grid.radius
    field_simp
  have hl : (l.val : ℝ) ≤ ((N - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ l.isLt
  unfold point
  exact ⟨le_add_of_nonneg_right (by positivity), by
    linarith [div_le_div_of_nonneg_right hl h.le]⟩

theorem point_injective (N k : ℕ) (c : ℝ) : Function.Injective (point N k c) := by
  intro i j hij
  have h : 0 < (Grid.len N k : ℝ) := by exact_mod_cast Grid.len_pos N k
  unfold point at hij
  have he := (div_left_inj' h.ne').mp (add_left_cancel hij)
  exact Fin.ext (Nat.cast_injective he)

/-- The atomic probability candidate on the real axis. -/
def atomic (N k : ℕ) (c : ℝ) (w : Fin (N - k + 1) → ℝ) : Measure ℝ :=
  ∑ l, ENNReal.ofReal (w l) • Measure.dirac (point N k c l)

/-- These are masses of singletons of an arbitrary input law. -/
def weights (N k : ℕ) (c : ℝ) (μ : Measure ℝ) (l : Fin (N - k + 1)) : ℝ :=
  μ.real {point N k c l}

private theorem atomic_mass {w : Fin (N - k + 1) → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ℝ) :
    atomic N k c w univ = ENNReal.ofReal (∑ i, w i) := by
  rw [atomic, Measure.finset_sum_apply, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
  simp [Measure.smul_apply]

private theorem atomic_carried (c : ℝ) (w : Fin (N - k + 1) → ℝ) :
    (atomic N k c w).support ⊆
      Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2) := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  unfold atomic
  refine ae_finsetSum_measure_iff.mpr fun l _ => ?_
  apply Measure.ae_smul_measure
  exact (ae_dirac_iff (p := fun x => x ∈ Icc (c - Grid.radius N k / π / 2)
    (c + Grid.radius N k / π / 2)) measurableSet_Icc).mpr (point_mem c l)

private theorem atomic_moment {w : Fin (N - k + 1) → ℝ} (hw : ∀ i, 0 ≤ w i) (c t : ℝ) :
    (∫ x, Exchange.wave t (radians c x) ∂atomic N k c w) =
      ∑ l, (w l : ℂ) * Exchange.wave t (Grid.node N k l.val) := by
  unfold atomic
  rw [integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw l), integral_dirac, radians_point]
    exact Complex.real_smul
  · intro l _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The finite equations are equivalent to the full real-line dual conditions
on this grid, including normalization of the measure. -/
theorem valid_iff_atomic_dual (hrange : range freq = Grid.terminal N k)
    {w : Fin (N - k + 1) → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ℝ) :
    Grid.Valid N k w ↔
      IsProbabilityMeasure (atomic N k c w) ∧
      (atomic N k c w).support ⊆
        Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2) ∧
      ∀ i, Dual.fourier (atomic N k c w) (freq i) = 0 := by
  constructor
  · rintro ⟨_, hsum, hz⟩
    refine ⟨⟨by rw [atomic_mass hw, hsum, ENNReal.ofReal_one]⟩, atomic_carried c w, ?_⟩
    intro i
    have hm : freq i ∈ Grid.terminal N k := hrange ▸ mem_range_self i
    obtain ⟨n, hn, hn', he⟩ := hm
    rw [← he, ← integral_wave_zero_iff _ _ c, atomic_moment hw]
    exact hz n hn hn'
  · rintro ⟨hμ, _, hz⟩
    refine ⟨hw, ?_, ?_⟩
    · have hmass := hμ.measure_univ
      rwa [atomic_mass hw, ENNReal.ofReal_eq_one] at hmass
    · intro n hn hn'
      have hm : (n : ℝ) ∈ Grid.terminal N k := ⟨n, hn, hn', rfl⟩
      rw [← hrange] at hm
      obtain ⟨i, hi⟩ := hm
      rw [← atomic_moment hw c, integral_wave_zero_iff, ← hi]
      exact hz i

private theorem atomic_of_nodes {c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, Grid.atNode N k (radians c x)) :
    μ = atomic N k c (weights N k c μ) := by
  let e : Fin (N - k + 1) ↪ ℝ := ⟨point N k c, point_injective N k c⟩
  have hmem : ∀ᵐ x ∂μ, x ∈ Finset.univ.map e := by
    filter_upwards [h] with x hx
    obtain ⟨l, hl, heq⟩ := hx
    let j : Fin (N - k + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    refine Finset.mem_map.mpr ⟨j, Finset.mem_univ _, ?_⟩
    have hrad : radians c (point N k c j) = radians c x :=
      (radians_point c j).trans heq.symm
    have hpi : 2 * π ≠ 0 := by positivity
    have hsub : point N k c j - c = x - c := mul_left_cancel₀ hpi hrad
    change point N k c j = x
    linarith
  have hdecomp := Measure.ae_mem_finset_iff.mp hmem
  rw [Finset.sum_map] at hdecomp
  unfold atomic weights
  simp_rw [ofReal_measureReal (measure_ne_top μ _)]
  exact hdecomp

/-- An arbitrary dual probability on the critical interval is forced onto
the whole candidate grid, allowing individual weights to vanish at this stage. -/
theorem dual_is_grid (hrange : range freq = Grid.terminal N k)
    {Q : ℝ → ℂ} (hQ : Exchange.Band (Grid.terminal N k) Q)
    (htest : ∀ x ∈ Icc (-Grid.radius N k) (Grid.radius N k),
      0 ≤ (Q x).re ∧ ((Q x).re = 0 ↔ Grid.atNode N k x))
    {c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ.support ⊆
      Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2))
    (hz : ∀ i, Dual.fourier μ (freq i) = 0) :
    Grid.Valid N k (weights N k c μ) ∧ μ = atomic N k c (weights N k c μ) := by
  have hz' : ∀ t ∈ Grid.terminal N k, Dual.fourier μ t = 0 := by
    rw [← hrange]
    rintro _ ⟨i, rfl⟩
    exact hz i
  have heq := band_contact hQ (fun x hx => (htest x hx).1) hs hz'
  have hsup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  have hnodes : ∀ᵐ x ∂μ, Grid.atNode N k (radians c x) := by
    filter_upwards [hsup, heq] with x hx he
    exact (htest _ (radians_mem (hs hx))).2.mp he
  have hdecomp := atomic_of_nodes hnodes
  refine ⟨?_, hdecomp⟩
  have hw : ∀ l, 0 ≤ weights N k c μ l := fun _ => measureReal_nonneg
  apply (valid_iff_atomic_dual hrange hw c).mpr
  rw [← hdecomp]
  exact ⟨inferInstance, hs, hz⟩

private theorem point_mem_support {c : ℝ} {μ : Measure ℝ} {l : Fin (N - k + 1)}
    (hw : 0 < weights N k c μ l) : point N k c l ∈ μ.support := by
  by_contra hmiss
  have hz : μ {point N k c l} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hmiss) Measure.measure_compl_support
  simp [weights, measureReal_def, hz] at hw

/-- The terminal-band theorem in turns. Its two inputs are exactly the angular
contact polynomial and the positive, unique solution of the finite moment
equations. The uniqueness conclusion ranges over all real-line probabilities,
and holds separately for every prescribed centre. -/
theorem terminal_eq_and_unique [Fintype ι] (hk : k < N)
    (hrange : range freq = Grid.terminal N k)
    (hQ : ∃ Q, Exchange.Band (Grid.terminal N k) Q ∧
      ∀ x ∈ Icc (-Grid.radius N k) (Grid.radius N k),
        0 ≤ (Q x).re ∧ ((Q x).re = 0 ↔ Grid.atNode N k x))
    (hw : ∃ w, Grid.Valid N k w ∧ (∀ l, 0 < w l) ∧
      ∀ v, Grid.Valid N k v → v = w) :
    Dual.M freq = Grid.radius N k / π ∧
      ∀ c : ℝ, ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
        μ.support ⊆ Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2) ∧
        ∀ i, Dual.fourier μ (freq i) = 0 := by
  obtain ⟨Q, hband, htest⟩ := hQ
  obtain ⟨w, hwv, hpos, huniq⟩ := hw
  have hf : ∀ i, 0 < freq i := by
    intro i
    have hi : freq i ∈ Grid.terminal N k := hrange ▸ mem_range_self i
    obtain ⟨n, hn, _, heq⟩ := hi
    rw [← heq]
    exact Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hn)
  have hN : (N : ℝ) ∈ range freq := by
    rw [hrange]
    exact ⟨N, hk, le_rfl, rfl⟩
  obtain ⟨i, _⟩ := hN
  letI : Nonempty ι := ⟨i⟩
  have hwLaw (c : ℝ) := (valid_iff_atomic_dual hrange hwv.1 c).mp hwv
  constructor
  · have hL := div_pos (Grid.radius_pos hk) pi_pos
    have hupper : Dual.M freq ≤ Grid.radius N k / π :=
      (Dual.supportsDual_iff_M_le hf 0 hL.le).mp ⟨atomic N k 0 w, hwLaw 0⟩
    refine le_antisymm hupper ?_
    obtain ⟨μ, hμ, hs, hz⟩ :=
      (Dual.supportsDual_iff_M_le hf 0 (Dual.M_pos hf).le).mpr le_rfl
    have hs' : μ.support ⊆
        Icc (0 - Grid.radius N k / π / 2) (0 + Grid.radius N k / π / 2) := by
      intro x hx
      obtain ⟨hl, hr⟩ := hs hx
      exact ⟨by linarith, by linarith⟩
    have hwμ := huniq _ (dual_is_grid hrange hband htest hs' hz).1
    have hleft : 0 < weights N k 0 μ 0 := by rw [hwμ]; exact hpos 0
    have hmem := (hs (point_mem_support hleft)).1
    simp only [point, Fin.val_zero, Nat.cast_zero, zero_div, add_zero] at hmem
    linarith
  · intro c
    refine ⟨atomic N k c w, hwLaw c, ?_⟩
    rintro μ ⟨hμ, hs, hz⟩
    obtain ⟨hv, heq⟩ := dual_is_grid hrange hband htest hs hz
    exact heq.trans (congrArg (atomic N k c) (huniq _ hv))

end TrigonometricGaps.Angular
