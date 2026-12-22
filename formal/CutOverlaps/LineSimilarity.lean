import CutOverlaps.LineBalls
import CutOverlaps.LineExponent
import CutOverlaps.QuotientFinal

/-!
The affine branch of the interval theorem, including both signs,
stationary cut sources, and bi-Lipschitz changes of coordinates.
The quotient hypothesis is empty below dimension one. At dimension
one the general upper bound on the projection entropy suffices.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components Dictionary Dictionary.Transfer

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ}

theorem Frame.thin (q : Frame f) (d : Distortion.Data f segment)
    (r : Realized f segment Unit) (p : Process A) (hp : p.Positive)
    (h : r.Intrinsic p) (thin : r.observation.ratio p < 1) :
    rateOf r.system.inner p ≤ r.observation.projectionEntropy p := by
  have dim := q.exact r p d.forward h
  have zero := RatioMark.rate_maps p q.positive q.contract q.isometry (q.sign_rate p)
  have rare := (Past.Quotient.image_result p q.clock q.bounded hp dim zero
    (fun le => (not_le_of_gt thin le).elim)).2
  have eq : rateOf q.letter p = r.observation.ratio p * Natural.chi p q.marker :=
    Similarity.equality hp q.positive q.contract q.isometry q.bounded (q.sign_rate p) dim rare
  refine (q.rate_bound d.forward r p).trans_eq ?_
  rw [eq,q.exponent_eq d r p,Phase.Presentation.ratio,div_mul_cancel₀ _ h.1.ne']

theorem Chart.formula (q : Chart f) (sys : Interval f)
    (r : Realized f segment Unit) (p : Process A) (hp : p.Positive) :
    r.IntervalFormula p := by
  have live : segment.Nonempty := ⟨0,origin⟩
  have upper : ∀ i, ∀ x ∈ segment, ‖deriv (f i) x‖ < 1 :=
    fun i x hx => by rw [Real.norm_eq_abs]; exact (sys.slope i x hx).2
  obtain ⟨d⟩ := Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic upper
  have h := r.intrinsic p hp isCompact_Icc live sys.forward sys.analytic upper
  have cap : r.observation.ratio p ≤ 1 := by
    simpa using r.observation.ratio_cap d live r.contains p
  apply r.interval_formula p d live
  refine le_antisymm (le_min cap (div_le_div_of_nonneg_right h.2.2.1 h.1.le)) ?_
  rcases cap.eq_or_lt with full | thin
  · exact (min_le_left _ _).trans_eq full.symm
  obtain ⟨b⟩ := q.frame
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (b.thin d r p hp h thin) h.1.le)

/-- The common chart need only be bi-Lipschitz on the closed interval. -/
theorem straight (sys : Interval f) (q : Chart f) (p : Process A) (hp : p.Positive) :
    Conclusion f p := by
  obtain ⟨r,_,_⟩ := Realized.unit_intrinsic sys.forward sys.analytic sys.slope
  exact from_interval r p (q.formula sys r p hp)

/-- Ordinary similarities, with no change of coordinates supplied and
no irreducibility or separation requirement, including the point case. -/
theorem affine (m b : A → ℝ) (inv : ∀ i, MapsTo (fun x => m i * x + b i) segment segment)
    (size : ∀ i, 0 < |m i| ∧ |m i| < 1) (p : Process A) (hp : p.Positive) :
    Conclusion (fun i x => m i * x + b i) p := by
  let f (i : A) (x : ℝ) := m i * x + b i
  have sys : Interval f := by
    refine ⟨inv,?_,?_⟩
    · intro i x _
      exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
    intro i x _
    have eq : HasDerivAt (f i) (m i) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (m i)).add_const (b i)
    rw [eq.deriv]
    exact size i
  have chart : Chart f := by
    refine ⟨id,m,size,1,zero_lt_one,?_,?_,?_⟩
    · simp
    · simp
    intro i x _
    simp [f]
  exact straight sys chart p hp

end CutOverlaps.Line
