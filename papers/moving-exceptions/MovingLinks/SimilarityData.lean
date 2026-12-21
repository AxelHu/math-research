import MovingLinks.AddressProduct
import ResonantClocks.FibreEscape
import SimilarityDimension.Clock

/-! One full set of Bernoulli data for both the Fourier and
the analytic inputs. The alphabet can vary with the factor. -/
noncomputable section
namespace MovingLinks.Similarities
open MeasureTheory SimilarityDimension DiagonalDimension ResonantClocks.CodedEscape
open ResonantClocks.Sublevel ConditionalPowers.BernoulliPrepend ConditionalPowers.TransferStops
open scoped ENNReal

section One
variable {A X : Type*} [Fintype A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] (D : SIFS A X)

def linear (a : A) : X →L[ℝ] X :=
  D.r a • (D.U a).toContinuousLinearEquiv.toContinuousLinearMap

omit [FiniteDimensional ℝ X] in
theorem length (a : A) (v : X) :
    ‖linear D a v‖ = Real.exp (-D.step a)*‖v‖ := by
  change ‖D.r a • D.U a v‖ = _
  rw [norm_smul,Real.norm_of_nonneg (D.rpos a).le,LinearIsometryEquiv.norm_map,
    SIFS.step,neg_neg,Real.exp_log (D.rpos a)]

theorem recursion (z : ℕ → A) :
    D.code z = D.b (z 0) + linear D (z 0) (D.code (fun j => z (j+1))) := by
  have h := D.code_lead (z 0) (fun j => z (j+1))
  have hz : lead (z 0) (fun j => z (j+1)) = z := by
    funext j
    cases j <;> rfl
  rw [hz] at h
  exact h

variable [MeasurableSpace X] [BorelSpace X] [m : MeasurableSpace A] [MeasurableSingletonClass A]

omit [BorelSpace X] in
theorem single_law :
    (Measure.infinitePi (fun _ : ℕ => digitLaw D.μ)).map D.code = D.measure := by
  have he : m = ⊤ := by
    ext s
    exact iff_of_true (Set.toFinite s).measurableSet trivial
  subst m
  rfl

end One

variable {I : Type*} [Fintype I] {A Y : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    (D : ∀ i, SIFS (A i) (Y i))

omit [∀ i, FiniteDimensional ℝ (Y i)] in
theorem bounds :
    ∃ b B : ℝ, 0 < b ∧ 0 ≤ B ∧ (∀ i a, b ≤ (D i).step a) ∧
      (∀ i a, (D i).step a ≤ B) := by
  obtain ⟨L,hL⟩ := Finite.exists_le (fun p : Σ i, A i =>
    max ((D p.1).step p.2) ((D p.1).step p.2)⁻¹)
  let B := max 1 L
  have hp : 0 < B := one_pos.trans_le (le_max_left ..)
  refine ⟨B⁻¹,B,inv_pos.mpr hp,hp.le,?_,?_⟩
  · intro i a
    exact (inv_le_comm₀ hp ((D i).step_pos a)).mpr
      ((le_max_right ..).trans ((hL ⟨i,a⟩).trans (le_max_right ..)))
  · intro i a
    exact (le_max_left ..).trans ((hL ⟨i,a⟩).trans (le_max_right ..))

theorem radius :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Addr A, ‖fun i => (D i).code (z i)‖ ≤ R := by
  obtain ⟨R,hR⟩ := Finite.exists_le (fun i => ((D i).radius : ℝ))
  refine ⟨max 0 R,le_max_left ..,fun z => (pi_norm_le_iff_of_nonneg (le_max_left ..)).mpr ?_⟩
  intro i
  exact (norm_code _ _).trans ((hR i).trans (le_max_right ..))

variable [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
variable [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem law_eq :
    (addressLaw (fun i => digitLaw (D i).μ)).map
      (fun z : Addr A => fun i => (D i).code (z i)) = law D := by
  rw [product_law _ (fun i => (D i).code) (fun i => (D i).code_meas)]
  exact congrArg Measure.pi (funext fun i => single_law (D i))

#print axioms law_eq
end MovingLinks.Similarities
