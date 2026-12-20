import SpectralSampling.Ergodic

/-!
# A single finite orbit in the ergodic case
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

variable {μ : Measure ℝ}

theorem normalized_ae (h : MeasurePreserving twice μ μ) :
    ∀ᵐ x ∂μ, x ∈ Set.Ico (0:ℝ) 1 := by
  rw [ae_iff]
  change μ (Set.Ico (0:ℝ) 1)ᶜ = 0
  rw [← h.map_eq, Measure.map_apply h.measurable measurableSet_Ico.compl]
  have hz : twice ⁻¹' (Set.Ico (0:ℝ) 1)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  rw [hz, measure_empty]

theorem iterate_fract {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (r : ℕ) :
    twice^[r] x = Int.fract ((2:ℝ)^r*x) := by
  induction r with
  | zero => simp [Int.fract_eq_self.mpr hx]
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Int.fract_eq_fract.mpr
    refine ⟨-2*⌊(2:ℝ)^r*x⌋,?_⟩
    unfold Int.fract
    push_cast
    ring

theorem iterate_period {x : ℝ} {r : ℕ} (hx : x ∈ Set.Ico (0:ℝ) 1) (hp : periodic x r) :
    twice^[r] x = x := by
  rw [iterate_fract hx]
  conv_rhs => rw [← Int.fract_eq_self.mpr hx]
  obtain ⟨k,hk⟩ := hp
  exact Int.fract_eq_fract.mpr ⟨k,by linarith⟩

def orbit (r : ℕ) (x : ℝ) := {y | ∃ i < r, twice^[i] x = y}

theorem orbit_finite (r : ℕ) (x : ℝ) : (orbit r x).Finite := by
  refine ((Set.finite_lt_nat r).image (fun i => twice^[i] x)).subset ?_
  rintro y ⟨i,hi,he⟩
  exact ⟨i,hi,he⟩

theorem orbit_step {x y : ℝ} {r : ℕ} (hr : 0 < r) (hx : twice^[r] x = x)
    (hy : y ∈ orbit r x) : twice y ∈ orbit r x := by
  obtain ⟨i,hi,rfl⟩ := hy
  by_cases h : i+1 < r
  · exact ⟨i+1,h,Function.iterate_succ_apply' _ _ _⟩
  · refine ⟨0,hr,?_⟩
    rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' twice i x, show i.succ = r by omega, hx]

theorem orbit_stable {x : ℝ} {r : ℕ} (hr : 0 < r) (hx : twice^[r] x = x)
    (hp : ∀ᵐ y ∂μ, twice^[r] y = y) : Stable μ (orbit r x) := by
  refine ⟨(orbit_finite r x).measurableSet,?_⟩
  filter_upwards [hp] with y hy
  refine propext ⟨?_,orbit_step hr hx⟩
  intro hh
  have he (i : ℕ) : twice^[i] (twice y) ∈ orbit r x := by
    induction i with
    | zero => exact hh
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact orbit_step hr hx ih
  have hu := he (r-1)
  rw [← Function.iterate_succ_apply, show (r-1).succ = r by omega, hy] at hu
  exact hu

def oneOrbit (μ : Measure ℝ) (r : ℕ) : Prop :=
  ∃ x, twice^[r] x = x ∧ ∀ᵐ y ∂μ, y ∈ orbit r x

variable [IsProbabilityMeasure μ]

theorem concentrated (h : Ergodic twice μ) {r : ℕ} (hr : 0 < r)
    (hp : ∀ᵐ x ∂μ, periodic x r) : oneOrbit μ r := by
  have ht : ∀ᵐ x ∂μ, twice^[r] x = x := by
    filter_upwards [normalized_ae h.toMeasurePreserving,hp] with x hx hh
    exact iterate_period hx hh
  by_contra hn
  have he : ∀ᵐ x ∂μ, ∀ q : ℚ, twice^[r] (q:ℝ) = q → x ∉ orbit r q := by
    rw [ae_all_iff]
    intro q
    by_cases hq : twice^[r] (q:ℝ) = q
    · have hb := orbit_stable hr hq ht
      rcases h.quasiErgodic.ae_mem_or_ae_notMem₀ hb.meas.nullMeasurableSet hb.same with ha | ha
      · exact False.elim (hn ⟨q,hq,ha⟩)
      · exact ha.mono (fun _ hu _ => hu)
    · exact Eventually.of_forall (fun _ hy => False.elim (hq hy))
  obtain ⟨x,hx,hf,ha⟩ := (hp.and (ht.and he)).exists
  obtain ⟨q,rfl⟩ := rational_of_periodic hr hx
  exact ha q hf ⟨0,hr,rfl⟩

theorem dyadic_one_orbit (h : Ergodic twice μ) {J : ℕ}
    (ht : ∀ j ≥ J, dyadicBest μ j < 1/18) :
    ∃ r, 0 < r ∧ r ≤ periodBudget (2^J) ∧ oneOrbit μ r := by
  obtain ⟨r,hr,hL,hp⟩ := dyadic_ergodic h ht
  exact ⟨r,hr,hL,concentrated h hr hp⟩

theorem integer_one_orbit (h : Ergodic twice μ) {M : ℕ} (hM : 0 < M)
    {ε : ℝ} (he : 0 < ε) (ht : ∀ m ≥ M, (m:ℝ)*bestSquared μ m < 1/16-ε) :
    ∃ r, 0 < r ∧ oneOrbit μ r := by
  obtain ⟨r,hr,hp⟩ := integer_ergodic h hM he ht
  exact ⟨r,hr,concentrated h hr hp⟩

end
end SpectralSampling
