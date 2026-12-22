import CutOverlaps.PlaneGainEmbed
import CutOverlaps.GroupGainTable

/-! Every finite planar array of integer readings admits an exact
scalar projection of the sums at a given length. A projection at
one length may be used as a lower bound at every other length. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells

abbrev Code := ℤ × ℤ →+ ℤ

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : Code) (x : X → ℤ × ℤ)

theorem cost_eq (good : InjOn e (range x)) :
    GroupGain.cost μ (fun y => e (x y)) = GroupGain.cost μ x := by
  have same : label (fun y => e (x y)) = label x := by
    apply Cells.ext
    intro z
    ext y
    exact ⟨fun eq => good (mem_range_self y) (mem_range_self z) eq,congrArg e⟩
  unfold GroupGain.cost Dictionary.price
  rw [same]

theorem cost_le : GroupGain.cost μ (fun y => e (x y)) ≤ GroupGain.cost μ x := by
  have ref : (label x).refines (label (fun y => e (x y))) :=
    fun _ _ h => congrArg e h
  exact Shared.monotone μ ref (blank _)

variable {S B : Type*}
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (P : Measure S) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
  (r : S → B → ℤ × ℤ)

def tower {n : ℕ} (s : Fin n → S) (x : Fin n → B) := ∑ i, r (s i) (x i)

def slope (n : ℕ) := ∫ s, GroupGain.cost (copies Q n) (tower r s) ∂(copies P n)

def column (e : Code) (s : S) (b : B) := e (r s b)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B] in
theorem project {n : ℕ} (s : Fin n → S) :
    GroupGain.total (column r e) s = fun x => e (tower r s x) := by
  funext x
  simp only [tower,map_sum,GroupGain.total,column]

def Keeps (n : ℕ) (e : Code) : Prop :=
  ∀ s : Fin n → S, InjOn e (range (tower r s))

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace B]
    [MeasurableSingletonClass B] in
theorem keeps (n : ℕ) : ∃ e : Code, Keeps r n e := by
  let f (w : (Fin n → S) × (Fin n → B)) := tower r w.1 w.2
  obtain ⟨a,h⟩ := embed_set (finite_range f)
  refine ⟨a,fun s => h.mono ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨(s,x),rfl⟩

omit [MeasurableSingletonClass S] [Finite S] [IsProbabilityMeasure P] in
theorem projected {n : ℕ} (h : Keeps r n e) :
    GroupGain.rate P Q (column r e) n = slope P Q r n := by
  unfold GroupGain.rate slope
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  dsimp only
  rw [project,cost_eq _ _ _ (h s)]

theorem lower (n : ℕ) : GroupGain.rate P Q (column r e) n ≤ slope P Q r n := by
  unfold GroupGain.rate slope
  refine integral_mono Integrable.of_finite Integrable.of_finite fun s => ?_
  rw [project]
  exact cost_le _ _ _

theorem increasing : Monotone (slope P Q r) := by
  intro n m le
  obtain ⟨a,h⟩ := keeps r n
  rw [← projected a P Q r h]
  exact (rate_mono P Q (column r a) le).trans (lower a P Q r m)

end CutOverlaps.PlaneGain
