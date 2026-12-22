import CutOverlaps.LineAngleBound
import CutOverlaps.EliminationReal

/-!
A failure criterion for the general real formula. The two experiments
are needed only for systems without a common straightening chart, in a
strict deficit with a genuine gap between the two entropy rates.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components Lift Geometric Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}

theorem possible_failure (sys : Interval f) (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (r : Realized f segment Unit) (e : Enclosure r) (p : Process A) (hp : p.Positive)
    (failure : ¬ Conclusion f p) :
    ¬ Nonempty (Chart f) ∧
    0 < r.observation.ratio p ∧ r.observation.ratio p < 1 ∧
    r.observation.projectionEntropy p < rateOf r.system.inner p ∧
    (¬ FiniteAngles p r.observation (modulus ℝ) ∨
      (¬ Elimination.RealLetters f segment) ∧ Products.Crowding f segment ∧ ¬ r.Closing) := by
  have upper : ∀ i, ∀ x ∈ segment, ‖deriv (f i) x‖ < 1 :=
    fun i x hx => by rw [Real.norm_eq_abs]; exact (sys.slope i x hx).2
  have live : segment.Nonempty := ⟨0,origin⟩
  have inter : (interior segment).Nonempty := by
    rw [segment,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  obtain ⟨d⟩ := Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic upper
  have h := r.intrinsic p hp isCompact_Icc live sys.forward sys.analytic upper
  have cap : r.observation.ratio p ≤ 1 := by
    simpa using r.observation.ratio_cap d live r.contains p
  have low : r.observation.ratio p ≤ rateOf r.system.inner p / r.observation.lyapunov p :=
    div_le_div_of_nonneg_right h.2.2.1 h.1.le
  have strict : r.observation.ratio p < min 1 (rateOf r.system.inner p / r.observation.lyapunov p) :=
    lt_of_le_of_ne (le_min cap low) fun eq => failure
      (from_interval r p (r.interval_formula p d live eq))
  obtain ⟨thin,less⟩ := lt_min_iff.mp strict
  have gap : r.observation.projectionEntropy p < rateOf r.system.inner p :=
    (div_lt_div_iff_of_pos_right h.1).mp less
  refine ⟨fun ⟨q⟩ => failure (straight sys q p hp),
    h.2.2.2.2.2.1.mpr moves,thin,gap,?_⟩
  by_cases angles : FiniteAngles p r.observation (modulus ℝ)
  · have facts := r.after_real_angles e isCompact_Icc inter sys.forward moves p hp thin angles
    exact Or.inr ⟨fun alg => gap.ne' (e.algebraic_equality alg isCompact_Icc inter sys.forward
        moves p hp thin angles),
      Products.crowded r facts.1 gap,fun close => gap.ne' (facts.2 close)⟩
  exact Or.inl angles

/-- The open part of the proof is explicit in the type of this argument.
It is enough to use one enclosure chosen independently of the law. -/
theorem reduction (geometry : Interval f → (¬ ∃ x ∈ segment, ∀ a, f a x = x) →
    (¬ Nonempty (Chart f)) → ∃ r : Realized f segment Unit, Enclosure r ∧
    ∀ p : Process A, p.Positive → 0 < r.observation.ratio p → r.observation.ratio p < 1 →
      r.observation.projectionEntropy p < rateOf r.system.inner p →
      FiniteAngles p r.observation (modulus ℝ) ∧
      ((¬ Elimination.RealLetters f segment) → r.Closing)) : Target f := by
  intro sys moves p hp
  by_cases h : Nonempty (Chart f)
  · exact straight sys h.some p hp
  obtain ⟨r,e,inputs⟩ := geometry sys moves h
  by_contra failure
  obtain ⟨_,pos,thin,gap,alternative⟩ := possible_failure sys moves r e p hp failure
  obtain ⟨angles,closing⟩ := inputs p hp pos thin gap
  rcases alternative with bad | ⟨nonalg,_,bad⟩
  · exact bad angles
  exact bad (closing nonalg)

end CutOverlaps.Line
