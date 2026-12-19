import PeakFlat.RenewalGaugeCocycle

/-! The paper's positive-time gauge with a unit padding at nonpositive
times. On an edge fully inside the positive region it has exactly
the phase-approximation error, not just an unspecified bound. -/
noncomputable section
namespace PeakFlat.PaddedPhaseGauge
open PeakFlat.CompletedTraceGauge PeakFlat.PhaseIntegerDistance
variable {I K : Type*}

def padGauge (u : ℤ→K→ℂ) (n : ℤ) (k : K) := if 0<n then u n k else 1

def edgeGauge (d : I→ℕ) (R : I→Equiv.Perm K) (a : ℤ→K→I→ℂ)
    (u : ℤ→K→ℂ) (n : ℤ) (k : K) (i : I) : ℂ :=
  a n k i*padGauge u (n-d i) (R i k)/padGauge u n k

theorem pad_norm (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (n : ℤ) (k : K) :
    ‖padGauge u n k‖=1 := by unfold padGauge; split <;> simp [hu]

theorem edge_gauge_norm (d : I→ℕ) (R : I→Equiv.Perm K) (a : ℤ→K→I→ℂ)
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (ha : ∀ n k i,‖a n k i‖=1)
    (n : ℤ) (k : K) (i : I) : ‖edgeGauge d R a u n k i‖=1 := by
  simp only [edgeGauge,norm_div,norm_mul,pad_norm _ hu,ha,mul_one,div_one]

theorem edge_gauge_late_error (d : I→ℕ) (R : I→Equiv.Perm K) (a b : ℤ→K→I→ℂ)
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1)
    (hg : ∀ n k i,u n k=b n k i*u (n-d i) (R i k))
    (n : ℤ) (k : K) (i : I) (h₀ : 0<n-(d i:ℤ)) :
    ‖edgeGauge d R a u n k i-1‖=‖a n k i-b n k i‖ := by
  have hn : 0<n := by omega
  have hne : u n k≠0 := by intro e; simpa [e] using hu n k
  simp only [edgeGauge,padGauge,h₀,hn,if_true]
  have E : a n k i*u (n-d i) (R i k)/u n k-1 =
      (a n k i-b n k i)*u (n-d i) (R i k)/u n k := by
    field_simp
    rw [hg n k i]
    ring
  rw [E,norm_div,norm_mul,hu,hu,mul_one,div_one]

theorem edge_gauge_early_error (d : I→ℕ) (R : I→Equiv.Perm K) (a : ℤ→K→I→ℂ)
    (u : ℤ→K→ℂ) (n : ℤ) (k : K) (i : I) (h₀ : n≤0) :
    edgeGauge d R a u n k i=a n k i := by
  have H : ¬0<n-(d i:ℤ) := by omega
  simp only [edgeGauge,padGauge,not_lt.mpr h₀,H,if_false,mul_one,div_one]

theorem genuine_edge_exponential_localization (d : I→ℕ) (R : I→Equiv.Perm K)
    (a b : ℤ→K→I→ℂ) (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1)
    (ha : ∀ n k i,‖a n k i‖=1) (hg : ∀ n k i,u n k=b n k i*u (n-d i) (R i k))
    (D : ℕ) (hD : ∀ i,d i≤D) (q C : ℝ) (hq : 0<q) (hq₁ : q≤1) (hC : 0≤C)
    (hLate : ∀ (n : ℤ) k i,(D:ℤ)<n → ‖a n k i-b n k i‖≤C*q^n.natAbs)
    (hEarly : ∀ (n : ℤ) k i,n≤0 → ‖a n k i-1‖≤C*q^n.natAbs) :
    ∃ C'>0,∀ n k i,‖edgeGauge d R a u n k i-1‖≤C'*q^n.natAbs := by
  let E := 2/q^D
  have hE : 0<E := div_pos (by norm_num) (pow_pos hq _)
  refine ⟨E+C,add_pos_of_pos_of_nonneg hE hC,?_⟩
  have hCE (n : ℤ) : C*q^n.natAbs≤(E+C)*q^n.natAbs :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE.le) (pow_nonneg hq.le _)
  intro n k i
  by_cases he : n≤0
  · rw [edge_gauge_early_error _ _ _ _ _ _ _ he]
    exact (hEarly n k i he).trans (hCE n)
  by_cases hl : (D:ℤ)<n
  · rw [edge_gauge_late_error d R a b u hu hg n k i (by have := hD i; omega)]
    exact (hLate n k i hl).trans (hCE n)
  have hl' : n.natAbs≤D := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_of_pos (lt_of_not_ge he)]
    omega
  have hP : q^D≤q^n.natAbs := by
    have H : D=n.natAbs+(D-n.natAbs) := by omega
    nth_rw 1 [H]
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq₁)
  have hTwo : (2:ℝ)≤(E+C)*q^n.natAbs := by
    calc
      _ = E*q^D := by dsimp [E]; field_simp
      _ ≤ E*q^n.natAbs := mul_le_mul_of_nonneg_left hP hE.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (pow_nonneg hq.le _)
  have HB := norm_sub_le (edgeGauge d R a u n k i) (1:ℂ)
  rw [edge_gauge_norm d R a u hu ha,norm_one] at HB
  linarith only [HB,hTwo]

#print axioms genuine_edge_exponential_localization
end PeakFlat.PaddedPhaseGauge
