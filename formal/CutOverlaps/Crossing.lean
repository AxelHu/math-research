import CutOverlaps.Localized
import MobiusOverlaps.Blocks

/-! First crossing among a nested sequence of readings. The two
measures need not agree on the atoms. This avoids transporting any
chosen version of a conditional expectation between the two ends. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped ENNReal Classical Function
namespace CutOverlaps

variable {X A : Type*} [MeasurableSpace X]

structure Reading (X A : Type*) [MeasurableSpace X] where
  read : ∀ n, X → Word A n
  measurable : ∀ n w, MeasurableSet {x | read n x = w}
  nested : ∀ ⦃m n⦄, m ≤ n → ∀ ⦃x y⦄, read n x = read n y → read m x = read m y

theorem weak_disjoint {I : Type*} [Countable I] {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {S : Set X} (hS : MeasurableSet S)
    {F : I → Set X} (hm : ∀ i, MeasurableSet (F i)) (hd : Pairwise (Disjoint on F))
    {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i, θ * P.real (F i) ≤ Q.real (S ∩ F i)) :
    θ * P.real (⋃ i, F i) ≤ Q.real S := by
  have d : Pairwise (Disjoint on (fun i => S ∩ F i)) := by
    intro i j hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  have a : ENNReal.ofReal θ * P (⋃ i, F i) ≤ Q S := by
    calc
      _ = ∑' i, ENNReal.ofReal θ * P (F i) := by
        rw [measure_iUnion hd hm,ENNReal.tsum_mul_left]
      _ ≤ ∑' i, Q (S ∩ F i) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        have b := ENNReal.ofReal_le_ofReal (h i)
        rwa [ENNReal.ofReal_mul hθ,measureReal_def,measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)] at b
      _ = Q (⋃ i, S ∩ F i) := (measure_iUnion d (fun i => hS.inter (hm i))).symm
      _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_left)
  have b := ENNReal.toReal_mono (measure_ne_top _ _) a
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hθ] at b

namespace Reading

variable (r : Reading X A) (P Q : Measure X) (S : Set X) (θ : ℝ)

def hit (n : ℕ) (w : Word A n) : Prop :=
  θ * P.real {x | r.read n x = w} < Q.real (S ∩ {x | r.read n x = w})

def exceptional : Set X := {x | ∃ n, r.hit P Q S θ n (r.read n x)}

def first (z : Σ n : ℕ, Word A n) : Prop :=
  r.hit P Q S θ z.1 z.2 ∧ ∀ m < z.1, ∀ x, r.read z.1 x = z.2 →
    ¬ r.hit P Q S θ m (r.read m x)

def cell (z : {z // r.first P Q S θ z}) := {x | r.read z.val.1 x = z.val.2}

theorem cover : r.exceptional P Q S θ = ⋃ z, r.cell P Q S θ z := by
  ext x
  constructor
  · intro hx
    change ∃ n, r.hit P Q S θ n (r.read n x) at hx
    let n := Nat.find hx
    have h : r.first P Q S θ ⟨n,r.read n x⟩ := by
      refine ⟨Nat.find_spec hx,fun m hm y hy => ?_⟩
      rw [r.nested hm.le hy]
      exact Nat.find_min hx hm
    exact mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩
  · intro hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    refine ⟨z.val.1,?_⟩
    rw [show r.read z.val.1 x = z.val.2 from hz]
    exact z.property.1

theorem disjoint : Pairwise (Disjoint on r.cell P Q S θ) := by
  intro i j hij
  refine disjoint_left.mpr fun x hi hj => ?_
  have ei : r.read i.val.1 x = i.val.2 := hi
  have ej : r.read j.val.1 x = j.val.2 := hj
  rcases lt_trichotomy i.val.1 j.val.1 with h|h|h
  · exact j.property.2 _ h x ej (by rw [ei]; exact i.property.1)
  · apply hij
    apply Subtype.ext
    calc
      i.val = ⟨i.val.1,r.read i.val.1 x⟩ := by rw [ei]
      _ = ⟨j.val.1,r.read j.val.1 x⟩ := congrArg (fun n => Sigma.mk n (r.read n x)) h
      _ = j.val := by rw [ej]
  · exact i.property.2 _ h x ei (by rw [ej]; exact j.property.1)

variable [Countable A]

theorem exceptional_measurable : MeasurableSet (r.exceptional P Q S θ) := by
  rw [r.cover]
  exact MeasurableSet.iUnion fun z => r.measurable z.val.1 z.val.2

theorem weak [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hS : MeasurableSet S) (hθ : 0 ≤ θ) :
    θ * P.real (r.exceptional P Q S θ) ≤ Q.real S := by
  rw [r.cover]
  exact weak_disjoint (F := r.cell P Q S θ) hS (fun z => r.measurable z.val.1 z.val.2)
    (r.disjoint P Q S θ) hθ (fun z => le_of_lt z.property.1)

end Reading

end CutOverlaps
