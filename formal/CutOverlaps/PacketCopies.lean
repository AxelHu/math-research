import CutOverlaps.PacketReplicas

/-! Identical group activation probabilities and one-copy charges
are evaluated using a single copy of the original product law. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer
variable {E L K F : Type*} [Fintype K] {m : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (f : Fin m → E → L) (Y : Fin m → E → Space K)
    (θ : K → Fin 3) (r : ℕ)

def oldRate (n : ℕ) (η : ℝ) :=
  (Narrow.copies p).real {x | η ≤ totalVariance p (tags f Y θ n) Y n x}

theorem equal_rates (hr : 0 < r) (n : ℕ) (η : ℝ) :
    activeRate (repeatRows r p) (repeatRows r f) (repeatRows r Y)
      (owner r m) θ n η = oldRate p f Y θ n η := by
  let D := tags f Y θ n
  let B := {x | η ≤ totalVariance p D Y n x}
  have h (j : Fin r) : (Narrow.copies (repeatRows r p)).real
      (hot (repeatRows r p) (tags (repeatRows r f) (repeatRows r Y) θ n)
        (repeatRows r Y) (owner r m) n η j) = oldRate p f Y θ n η := by
    have e : hot (repeatRows r p) (tags (repeatRows r f) (repeatRows r Y) θ n)
        (repeatRows r Y) (owner r m) n η j =
          (fun y => (replicas p r).symm y j) ⁻¹' B := by
      ext y
      exact congrArg (fun s => η ≤ s) (group_sum p r
        (fun i a => variance (p i) (D i) a (Y i) n) j y) |>.to_iff
    rw [e,measureReal_def,(group_law p r j).measure_preimage
      (Set.to_countable B).measurableSet.nullMeasurableSet]
    rfl
  simp only [activeRate,incidence,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

omit [IsProbabilityMeasure P] in
theorem pair_law (j : Fin r) :
    MeasurePreserving (fun z : F × Samples (repeatRows r p) => (z.1,(replicas p r).symm z.2 j))
      (P.prod (Narrow.copies (repeatRows r p))) (P.prod (Narrow.copies p)) := by
  refine ⟨measurable_of_finite _,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  let g := fun z => (replicas p r).symm z j
  have h : (fun z : F × Samples (repeatRows r p) => (z.1,g z.2)) ⁻¹' {(x,y)} =
      {x} ×ˢ (g ⁻¹' {y}) := by ext; simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),h,
    Measure.prod_prod,(group_law p r j).measure_preimage
      (measurableSet_singleton y).nullMeasurableSet,←Set.singleton_prod_singleton,
    Measure.prod_prod]

def onePrice (t n : ℕ) (z : Space K) :=
  H (P.prod (Narrow.copies p)) n (fun y => z+combined X p Y t y)

theorem equal_price (j : Fin r) (t n : ℕ) (z : Space K) :
    H (P.prod (Narrow.copies (repeatRows r p))) n
      (addPiece X (repeatRows r p) (repeatRows r Y) (owner r m) t (fun _ => z) j) =
      onePrice P X p Y t n z := by
  let g (w : F × Samples (repeatRows r p)) := (w.1,(replicas p r).symm w.2 j)
  let R (w : F × Samples p) := z + combined X p Y t w
  have e : addPiece X (repeatRows r p) (repeatRows r Y) (owner r m) t (fun _ => z) j =
      fun w => R (g w) := by
    funext w
    have h := group_sum p r (fun i a => Y i ((p i).value a)) j w.2
    change (z+(2:ℝ)^t • (∑ i ∈ members (owner r m) j,
      Y (slot r m i) ((p (slot r m i)).value (w.2 i)))) + X w.1 =
        z + (X w.1 + (2:ℝ)^t • old p Y ((replicas p r).symm w.2 j))
    rw [h,old]
    abel
  have a := Cells.read_entropy (pair_law P p r j).measurable
    (P.prod (Narrow.copies (repeatRows r p)))
    (label (fun w => (Natural.grid K).cell n (R w))) (Cells.blank _)
  rw [(pair_law P p r j).map_eq] at a
  rw [e]
  exact a

end CutOverlaps.Dictionary.Packet
