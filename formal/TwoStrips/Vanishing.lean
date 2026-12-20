import TwoStrips.InvariantSeries

/-!
# Vanishing energy and weak approximation by nonatomic invariant laws

The forward implication is the last proposition of Preprint 258.
The converse follows by testing the squared circle distance.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace TwoStrips.Critical

def origin : ProbabilityMeasure C := ⟨Measure.dirac 0,inferInstance⟩

lemma avoid_haar {σ : ℕ → ProbabilityMeasure C} (h : Tendsto σ atTop (𝓝 origin)) :
    ∀ᶠ n in atTop, (σ n : Measure C) ≠ volume := by
  let m : ProbabilityMeasure C := ⟨volume,⟨by rw [AddCircle.measure_univ]; norm_num⟩⟩
  have ne : origin ≠ m := by
    intro eq
    have same : (Measure.dirac (0:C)) {(0:C)} = volume {(0:C)} :=
      congrArg (fun ν : ProbabilityMeasure C => (ν : Measure C) {(0:C)}) eq
    letI := volume_atomless
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _),measure_singleton] at same
    exact one_ne_zero same
  exact (h.eventually_ne ne).mono (fun _ hn eq => hn (ProbabilityMeasure.toMeasure_injective eq))

def approximation (P : ℕ) : Prop :=
  ∃ σ : ℕ → ProbabilityMeasure C,
    (∀ n, invariant P (σ n) ∧ NoAtoms (σ n : Measure C) ∧ (σ n : Measure C) ≠ volume) ∧
    Tendsto σ atTop (𝓝 origin)

theorem vanishing_to_approximation (P : ℕ) (hP : 2 ≤ P)
    (zero : sInf (energies P) = 0) : approximation P := by
  choose σ inv atom bound using fun n : ℕ =>
    arbitrarily_small P hP zero (show 0 < 1/((n:ℝ)+1) by positivity)
  have lim : Tendsto (fun n => firstMoment (σ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => firstMoment_nonneg (σ n)) bound tendsto_one_div_add_atTop_nhds_zero_nat
  have weak : Tendsto σ atTop (𝓝 origin) := SeriesMoment.tendsto_dirac_zero_of_firstMoment σ lim
  obtain ⟨N,after⟩ := eventually_atTop.mp (avoid_haar weak)
  exact ⟨fun n => σ (n+N),fun n => ⟨inv _,atom _,after _ (Nat.le_add_left _ _)⟩,
    weak.comp (tendsto_add_atTop_nat N)⟩

lemma nonnegative (P : ℕ) : ∀ e ∈ energies P, 0 ≤ e := by
  rintro _ ⟨ν,_,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

lemma approximation_to_vanishing (P : ℕ) (near : approximation P) :
    sInf (energies P) = 0 := by
  obtain ⟨σ,valid,t⟩ := near
  have mem (i : ℕ) : (∫ z : C, ‖z‖^2 ∂(σ i : Measure C)) ∈ energies P := by
    letI : NoAtoms (σ i : Measure C) := (valid i).2.1
    exact ⟨σ i,⟨(valid i).1,
      (AddCircle.finite_torsion (1:ℝ) (Nat.succ_pos P)).measure_zero _⟩,rfl⟩
  have low := nonnegative P
  refine le_antisymm ?_ (le_csInf ⟨_,mem 0⟩ low)
  let f : BoundedContinuousFunction C ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z : C => ‖z‖^2,continuous_norm.pow 2⟩
  have w := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t f
  change Tendsto (fun i => ∫ z : C, ‖z‖^2 ∂(σ i : Measure C)) atTop
    (𝓝 (∫ z : C, ‖z‖^2 ∂Measure.dirac (0:C))) at w
  rw [integral_dirac,norm_zero,zero_pow (by decide : 2 ≠ 0)] at w
  exact ge_of_tendsto w (Eventually.of_forall fun i => csInf_le ⟨0,low⟩ (mem i))

/-- Energy zero is equivalent to weak approximation of the origin by
nonatomic invariant laws, all distinct from normalized Haar measure. -/
theorem vanishing_iff (P : ℕ) (hP : 2 ≤ P) :
    sInf (energies P) = 0 ↔ approximation P :=
  ⟨vanishing_to_approximation P hP,approximation_to_vanishing P⟩

end TwoStrips.Critical
