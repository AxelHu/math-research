import CutOverlaps.PacketGainRowReported
import CutOverlaps.PacketGainAtoms

/-! Read the full template and target arrays directly on the
stationary record path. The joint probability of each array factors
as a product of word laws even with extra labels on the records. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Line Cells
open scoped Classical

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {k : ℕ}

theorem rectangle (F : Fin k → Set A) :
    (independent ν).real {w | ∀ i, block 0 k w i ∈ F i} =
      ∏ i, ν.real (F i) := by
  let pos (i : Fin k) := ((0:ℕ):ℤ) + i.val
  have inj : Function.Injective pos := fun i j eq =>
    Fin.ext (Int.ofNat_inj.mp (add_left_cancel eq))
  let t := Function.extend pos F (fun _ => univ)
  let s := Finset.univ.image pos
  have val (i : Fin k) : t (pos i) = F i := inj.extend_apply _ _ _
  have pre : {w : Path A | ∀ i, block 0 k w i ∈ F i} = (s : Set ℤ).pi t := by
    ext w
    constructor
    · intro h j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      rw [val]
      exact h i
    · intro h i
      rw [← val i]
      exact h (pos i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [pre,measureReal_def,independent,Measure.infinitePi_pi _
    (fun j _ => (Set.toFinite (t j)).measurableSet),ENNReal.toReal_prod]
  unfold s
  rw [Finset.prod_image inj.injOn]
  simp only [val,measureReal_def]

variable {G X : Type*} (g : A → G) (u : A → X)

def arrays (k : ℕ) (w : Path A) :=
  (fun i => g (block 0 k w i),fun i => u (block 0 k w i))

def Factors (q : G → ℝ) (p : X → ℝ) : Prop :=
  ∀ i x, ν.real {a | g a = i ∧ u a = x} = q i * p x

theorem arrays_mass {q : G → ℝ} {p : X → ℝ} (law : Factors ν g u q p)
    (z : (Fin k → G) × (Fin k → X)) :
    (independent ν).real (arrays g u k ⁻¹' {z}) =
      productMass (CollisionSum.wordLaw q k) (CollisionSum.wordLaw p k) z := by
  let F (i : Fin k) := {a | g a = z.1 i ∧ u a = z.2 i}
  have e : arrays g u k ⁻¹' {z} = {w | ∀ i, block 0 k w i ∈ F i} := by
    ext w
    change arrays g u k w = z ↔ _
    rw [Prod.ext_iff]
    simp only [arrays,funext_iff,mem_setOf_eq,F,forall_and]
  rw [e,rectangle ν F]
  unfold Factors at law
  simp only [F,law,Finset.prod_mul_distrib,productMass,CollisionSum.wordLaw]

end DistinctPressure.PacketGain
