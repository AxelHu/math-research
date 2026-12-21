import CutOverlaps.PointDerivative
import CutOverlaps.ProfileCost

/-! One large set works simultaneously for every requested
grid length and every prefix past its linear threshold. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles

theorem derivative_test {M D : ℝ} {L : ℕ} (pos : 0 < M) (nz : 0 < D)
    (small : (L:ℝ)+bits (1/(2*M)) ≤ bits D) :
    M*D ≤ period L/2 := by
  have q : 0 < 1/(2*M) := by positivity
  rw [←bits_shift L q,bits,bits,div_le_div_iff_of_pos_right log_two_pos,neg_le_neg_iff,
    Real.log_le_log_iff nz (mul_pos (tolerance_pos _) q)] at small
  exact (mul_le_mul_of_nonneg_left small pos.le).trans_eq (by unfold period; field_simp)

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)

include d live sub in
theorem fast_prefix {n L : ℕ} {x : Path A}
    (small : (L:ℝ)+bits (1/(2*d.maximum)) ≤ Drift.total (shift 1) s.speed n x) :
    s.fast n L x := by
  intro y eq
  have code := Distortion.in_core s d.compact live sub d.forward
  have hx := code (shift n x)
  have hy := code (shift n y)
  have pp := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n x hx))
    (pow_nonneg (zero_le_one.trans d.big) n)
  rw [s.exact_sum d live sub] at small
  have cost := derivative_test (zero_lt_one.trans_le d.large) pp small
  rw [dist_comm,←s.word n x,←s.word n y,multiply_depends r.inner n eq,Subtype.dist_eq,
    r.value,r.value,dist_comm (s.point _)]
  exact (d.bilipschitz n x hx hy).1.trans (mul_le_mul_of_nonneg_right cost dist_nonneg)

variable [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

include d live sub in
theorem simultaneous_prefixes (p : Process A) {a ε : ℝ} (below : a < s.lyapunov p)
    (pos : 0 < ε) :
    ∃ B : Set (Path A), MeasurableSet B ∧ p.law.real Bᶜ ≤ ε ∧
      ∃ C : ℝ, ∀ n L : ℕ, (L:ℝ)+C ≤ n*a → ∀ x ∈ B, s.fast n L x := by
  obtain ⟨B,mB,price,k,uniform⟩ := Drift.uniform_lower (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live sub p)
    (fun x => (s.speed_range d live sub x).2) below pos
  refine ⟨B,mB,price,bits (1/(2*d.maximum))+k,?_⟩
  intro n L h x hx
  exact s.fast_prefix d live sub (by linarith only [h,uniform x hx n])

end CutOverlaps.Phase.Presentation
