import SliceOscillations.Distribution.Syndetic

/-! Every positive lag is an ergodic rotation. Equality in either
direction of the covariance bound would force a constant observation
after at most two such shifts. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Rigidity

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles Correlation Syndetic

theorem ergodic_lag {n : ℕ} (p : 0 < n) :
    Ergodic (fun x : Torus => x + n • Rotation.shift) volume := by
  apply AddCircle.ergodic_add_right.mpr
  have infinite : addOrderOf Rotation.shift = 0 :=
    AddCircle.ergodic_add_right.mp Rotation.ergodic
  apply addOrderOf_eq_zero_iff'.mpr
  intro m q
  rw [← mul_smul]
  exact addOrderOf_eq_zero_iff'.mp infinite (m*n) (Nat.mul_pos q p)

theorem changes {n : ℕ} (p : 0 < n) :
    ¬ (∀ᵐ x : Torus, centered (x + n • Rotation.shift) = centered x) := by
  intro h
  obtain ⟨c,a⟩ := (ergodic_lag p).ae_eq_const_of_ae_eq_comp₀
    Correlation.measurable.nullMeasurable h
  have same : ∀ᵐ x : Torus, phase x = c + Angles.value id := by
    filter_upwards [a] with x hx
    exact sub_eq_iff_eq_add.mp hx
  obtain ⟨_,e,b⟩ := (same.and LengthLaw.pos).exists
  apply (LengthLaw.short (b.trans_eq e)).ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [same] with x hx using hx.not_lt

theorem no_flip {n : ℕ} (p : 0 < n) :
    ¬ (∀ᵐ x : Torus, centered x = -centered (x + n • Rotation.shift)) := by
  intro h
  apply changes (Nat.add_pos_left p n)
  have mp := (ergodic_lag p).toMeasurePreserving.quasiMeasurePreserving
  filter_upwards [h,mp.ae h] with x a b
  rw [add_smul,← add_assoc]
  change centered (x+n • Rotation.shift) = -centered (x+n • Rotation.shift+n • Rotation.shift) at b
  exact (neg_neg _).symm.trans ((congrArg Neg.neg b.symm).trans a.symm)

theorem moved_ae (z : Torus) : moved z =ᵐ[volume] fun x => centered (x+z) := by
  have f : vector =ᵐ[volume] centered := square.coeFn_toLp
  exact (Lp.coeFn_compMeasurePreserving vector (preserving z)).trans
    ((preserving z).quasiMeasurePreserving.ae (p := fun x => vector x = centered x) f)

theorem moved_zero : moved 0 = vector := by
  apply Lp.ext
  have h := moved_ae 0
  simp only [add_zero] at h
  exact h.trans square.coeFn_toLp.symm

theorem plus {n : ℕ} (p : 0 < n) : vector + moved (n • Rotation.shift) ≠ 0 := by
  intro eq
  apply no_flip p
  have f : vector =ᵐ[volume] centered := square.coeFn_toLp
  have g : vector = -moved (n • Rotation.shift) := eq_neg_of_add_eq_zero_left eq
  rw [g] at f
  filter_upwards [f,Lp.coeFn_neg (moved (n • Rotation.shift)),
    moved_ae (n • Rotation.shift)] with x a b c
  exact a.symm.trans (b.trans (congrArg Neg.neg c))

theorem minus {n : ℕ} (p : 0 < n) : vector - moved (n • Rotation.shift) ≠ 0 := by
  intro eq
  apply changes p
  have f : vector =ᵐ[volume] centered := square.coeFn_toLp
  rw [sub_eq_zero.mp eq] at f
  exact (moved_ae _).symm.trans f

theorem norm_moved (z : Torus) : ‖moved z‖ = ‖vector‖ :=
  Lp.norm_compMeasurePreserving _ _

theorem bound (z : Torus) : |cov z| ≤ cov 0 := by
  rw [Correlation.inner,Correlation.inner,moved_zero,real_inner_self_eq_norm_sq,abs_div,
    abs_of_pos measureReal_univ_pos]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  have h := abs_real_inner_le_norm vector (moved z)
  rwa [norm_moved,← sq] at h

theorem strict {n : ℕ} (p : 0 < n) : |lag n| < cov 0 := by
  rw [lag,Correlation.inner,Correlation.inner,moved_zero,real_inner_self_eq_norm_sq,
    abs_div,abs_of_pos measureReal_univ_pos]
  apply (div_lt_div_iff_of_pos_right measureReal_univ_pos).mpr
  have u := sq_pos_of_pos (norm_pos_iff.mpr (plus p))
  have v := sq_pos_of_pos (norm_pos_iff.mpr (minus p))
  rw [norm_add_sq_real,norm_moved] at u
  rw [norm_sub_sq_real,norm_moved] at v
  rw [abs_lt]
  constructor <;> linarith

end SliceOscillations.Distribution.Rigidity
