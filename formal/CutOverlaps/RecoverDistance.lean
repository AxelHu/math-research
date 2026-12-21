import CutOverlaps.FastPrefixes
import CutOverlaps.PriceChoice

/-! Quantitative recovery of the terminal point from the exact
prefix and a fine observation, on one high-mass set common to
all prefixes whose linear budget fits inside that precision. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter
namespace CutOverlaps.Phase.Presentation
open Components Angles

theorem derivative_reverse {t D : ℝ} (nz : 0 < D) (big : bits D ≤ t) :
    tolerance t ≤ D := by
  have h := big.trans_eq (bits_tolerance t).symm
  rwa [bits,bits,div_le_div_iff_of_pos_right log_two_pos,neg_le_neg_iff,
    Real.log_le_log_iff (tolerance_pos _) nz] at h

theorem recovered {M D t δ q r : ℝ} {j L : ℕ}
    (nonneg : 0 ≤ M) (pos : 0 < D) (low : tolerance t ≤ D)
    (fine : t+j ≤ L) (sep : 2*M*period j < r)
    (image : q ≤ 2*period L) (source : D*δ ≤ M*q) : δ < r := by
  have h : period L ≤ D*period j := by
    apply (tolerance_anti fine).trans
    rw [Grid.tolerance_add]
    exact mul_le_mul_of_nonneg_right low (period_pos _).le
  apply lt_of_le_of_lt _ sep
  apply le_of_mul_le_mul_left _ pos
  refine source.trans ?_
  exact (mul_le_mul_of_nonneg_left
    (image.trans (mul_le_mul_of_nonneg_left h zero_le_two)) nonneg).trans_eq (by ring)

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)

def pastCell (n L : ℕ) := (words A n).pair (s.coding.cell 0 L)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
include d live sub in
theorem recover_at {n j L : ℕ} {r₀ t : ℝ} {x y : Path A}
    (high : Drift.total (shift 1) s.speed n x ≤ t)
    (fine : t+j ≤ L) (sep : 2*d.maximum*period j < r₀)
    (hit : y ∈ (s.pastCell n L).atPoint x) :
    dist (s.point (shift n x)) (s.point (shift n y)) < r₀ := by
  have code := Distortion.in_core s d.compact live sub d.forward
  have hx := code (shift n x)
  have hy := code (shift n y)
  have pos := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n x hx))
    (pow_nonneg (zero_le_one.trans d.big) n)
  rw [s.exact_sum d live sub] at high
  have q := s.lower x y _ (period_pos _).le (Coding.within_of_cell hit.2)
  rw [dist_comm,←s.word n x,←s.word n y,multiply_depends r.inner n hit.1,
    Subtype.dist_eq,r.value,r.value] at q
  rw [dist_comm]
  exact recovered (zero_le_one.trans d.large) pos (derivative_reverse pos high)
    fine sep q (d.bilipschitz n x hx hy).2

include d live sub in
theorem recovery_budget (p : Process A) {a ε r₀ : ℝ} (above : s.lyapunov p < a)
    (pos : 0 < ε) (small : 0 < r₀) :
    ∃ B : Set (Path A), MeasurableSet B ∧ p.law.real Bᶜ ≤ ε ∧
      ∃ C : ℝ, ∀ n L : ℕ, n*a+C ≤ L → ∀ x ∈ B, ∀ y ∈ (s.pastCell n L).atPoint x,
        dist (s.point (shift n x)) (s.point (shift n y)) < r₀ := by
  have nn (x : Path A) : 0 ≤ s.speed x :=
    (bits_nonneg d.small.1.le d.small.2.le).trans (s.speed_range d live sub x).1
  obtain ⟨B,mB,price,k,all⟩ := Drift.uniform_upper (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live sub p) nn above pos
  obtain ⟨j,pay⟩ := (TestGeometry.mesh_eventually (a := 2*d.maximum) (half_pos small)).exists
  refine ⟨B,mB,price,(k:ℝ)+j,?_⟩
  intro n L h x hx y hit
  exact s.recover_at d live sub (j := j) (all x hx n)
    (by linarith only [h]) (pay.trans_lt (half_lt_self small)) hit

end CutOverlaps.Phase.Presentation
