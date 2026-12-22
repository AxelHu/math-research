import CutOverlaps.LineSimilarity
import Mathlib.Probability.ProductMeasure

/-!
The stationary process for an independent source is constructed from
its one-letter law. Independence across a cut is proved on cylinders.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open Components

variable {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

def independent : Measure (Path A) := Measure.infinitePi (fun _ : ℤ => ν)

instance independent_probability : IsProbabilityMeasure (independent ν) := by
  unfold independent
  infer_instance

theorem independent_shift (b : ℤ) : (independent ν).map (shift b) = independent ν := by
  let e := (Equiv.addRight b).symm
  have eq : shift (A := A) b = ⇑(Equiv.piCongrLeft (fun _ : ℤ => A) e) := by
    funext x i
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp [shift,e]
  rw [eq]
  exact Measure.infinitePi_map_piCongrLeft (fun _ => ν) e

theorem independent_splice (b : ℤ) : joint (independent ν) b = independent ν := by
  apply Measure.eq_infinitePi (fun _ => ν)
  intro s t ht
  let past := s.filter (fun i => i < b)
  let future := s.filter (fun i => ¬i < b)
  have pre : (splice (A := A) b) ⁻¹' (s : Set ℤ).pi t =
      (past : Set ℤ).pi t ×ˢ (future : Set ℤ).pi t := by
    ext z
    change (∀ i ∈ s, (if i < b then z.1 i else z.2 i) ∈ t i) ↔
      (∀ i ∈ past, z.1 i ∈ t i) ∧ (∀ i ∈ future, z.2 i ∈ t i)
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hi
        simpa only [if_pos lt] using h i mem
      intro i hi
      obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hi
      simpa only [if_neg ge] using h i mem
    rintro ⟨l,r⟩ i hi
    split
    · exact l i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
    exact r i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
  rw [joint,Measure.map_apply (measurable_splice _) (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i)),pre,Measure.prod_prod,independent,
    Measure.infinitePi_pi _ (fun i _ => ht i),Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (fun i => i < b) (fun i => ν (t i))

def bernoulli : Process A where
  law := independent ν
  prob := inferInstance
  stationary := independent_shift ν
  cut := by rw [independent_splice]

variable [MeasurableSingletonClass A] (positive : ∀ a, 0 < ν.real {a})

include positive in
theorem bernoulli_positive : (bernoulli ν).Positive := by
  intro a
  have eq : (independent ν).map (fun w => w 0) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => ν) 0
  have val := positive a
  rw [measureReal_def,←eq,Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton a)] at val
  exact val

variable [Fintype A] [Nonempty A] {f : A → ℝ → ℝ}

include positive in
theorem independent_straight (sys : Interval f) (q : Chart f) :
    Conclusion f (bernoulli ν) :=
  straight sys q _ (bernoulli_positive ν positive)

include positive in
theorem independent_of_target (sys : Interval f) (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (proved : Target f) : Conclusion f (bernoulli ν) :=
  proved sys moves _ (bernoulli_positive ν positive)

end CutOverlaps.Line
