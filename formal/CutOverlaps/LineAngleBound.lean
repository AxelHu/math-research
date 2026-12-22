import CutOverlaps.LineRigidity
import CutOverlaps.LineObstruction

/-!
The absolute slopes of the conjugate maps depend on letter counts.
Within a localized cell, the untransformed log derivative is thus
covered by a bounded number of grid cells for each count vector.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Line.Frame
open Components Dictionary Angles TestGeometry Geometric Phase

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {f : A → ℝ → ℝ} (q : Frame f) (d : Distortion.Data f segment)
    (r : Realized f segment Unit) {l L C : ℕ}

def prediction (y : Path A) (G : Word A l) (a : A → Fin (l+1)) : ℝ :=
  (q.deviation l (extend G) (r.observation.point y) +
    Real.log (∏ i, (q.marker i).ratio ^ (a i).val)) / Real.log 2

theorem prediction_error (wide : d.rate / Real.log 2 ≤ C)
    (y : Path A) (U V : Word A l)
    (near : dist (TestGeometry.product f U (r.observation.point y))
      (TestGeometry.product f V (r.observation.point y)) ≤ period L) :
    |(modulus ℝ).vector r.observation y U () -
      q.prediction r y V (Similarity.tally l (extend U))| ≤ C * period L := by
  have b := (q.location d r y l l (extend U) (extend V)).trans
    (mul_le_mul_of_nonneg_left near d.rate_nonneg)
  have e := mul_le_mul_of_nonneg_right wide (period_pos L).le
  rw [div_mul_eq_mul_div] at e
  refine le_trans ?_ e
  change |Real.log ‖deriv (composeMaps f l (extend U)) (r.observation.point y)‖ / Real.log 2 -
    q.prediction r y V _| ≤ _
  rw [prediction,←Similarity.scalars,←RatioMark.ratio_word,←sub_div,abs_div,
    abs_of_pos log_two_pos]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  convert b using 2
  unfold deviation
  ring

variable [MeasurableSingletonClass A]

include q in
theorem angle_lists (wide : d.rate / Real.log 2 ≤ C)
    {label : Cells (Word A l)} (tight : Tight r.observation label L) (y : Path A) :
    Cells.Lists ((modulus ℝ).cells r.observation L y) label
      (Fintype.card ((A → Fin (l+1)) × Fin (2*C+1))) := by
  intro V
  let read := (modulus ℝ).vector (l := l) r.observation y
  let grid (U : Word A l) := fun j => digit L 0 (read U j)
  let z (a : A → Fin (l+1)) := digit L 0 (q.prediction r y V a)
  let S (e : (A → Fin (l+1)) × Fin (2*C+1)) :=
    {U : Word A l | grid U = fun _ => z e.1 + (e.2.val:ℤ) - C}
  refine ⟨Finset.univ.image S,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
  intro U hu
  let a := Similarity.tally l (extend U)
  have close := q.prediction_error d r wide y U V (tight y V U hu)
  have hi : grid U () ≤ z a + C := neighbor close
  have lo : z a ≤ grid U () + C := neighbor (by rw [abs_sub_comm]; exact close)
  let k : Fin (2*C+1) := ⟨(grid U () + C - z a).toNat,by omega⟩
  have eq : grid U = fun _ => z a + (k.val:ℤ) - C := by
    funext i
    rw [Subsingleton.elim i ()]
    dsimp only [k]
    omega
  refine Finset.mem_image.mpr ⟨(a,k),Finset.mem_univ _,?_⟩
  change {W | grid W = fun _ => z a + (k.val:ℤ) - C} = {W | grid W = grid U}
  rw [eq]

include q in
theorem angle_price (wide : d.rate / Real.log 2 ≤ C)
    {label : Cells (Word A l)} (tight : Tight r.observation label L)
    (μ : Measure (Word A l)) [IsProbabilityMeasure μ] (y : Path A) :
    Cells.entropy μ univ ((modulus ℝ).cells r.observation L y) label ≤
      (Fintype.card A : ℝ) * (Real.log (l+1) / Real.log 2) + Real.log (2*C+1) / Real.log 2 := by
  have positive : 0 < Fintype.card ((A → Fin (l+1)) × Fin (2*C+1)) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    positivity
  refine ((q.angle_lists d r wide tight y).price μ positive MeasurableSet.univ).trans_eq ?_
  rw [probReal_univ,one_mul,bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    add_div,mul_div_assoc]

end CutOverlaps.Line.Frame

namespace CutOverlaps.Line
open Components Angles Geometric

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → ℝ → ℝ}

theorem Chart.no_angles (q : Chart f) (sys : Interval f)
    (r : Realized f segment Unit) (p : Process A) :
    ¬ FiniteAngles p r.observation (modulus ℝ) := by
  obtain ⟨b⟩ := q.frame
  have upper : ∀ i, ∀ x ∈ segment, ‖deriv (f i) x‖ < 1 :=
    fun i x hx => by rw [Real.norm_eq_abs]; exact (sys.slope i x hx).2
  obtain ⟨d⟩ := Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic upper
  obtain ⟨C,wide⟩ := exists_nat_ge (d.rate / Real.log 2)
  apply no_angles_of_price r (Real.log (2*C+1) / Real.log 2) _ p
  intro l L label tight μ _ y
  exact b.angle_price d r wide tight μ y

end CutOverlaps.Line
