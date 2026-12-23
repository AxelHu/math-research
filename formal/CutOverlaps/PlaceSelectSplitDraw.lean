import CutOverlaps.PlaceSelectWatchFinal

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

structure Draw (A : Type*) where
  X : Type
  [finite : Fintype X]
  [live : Nonempty X]
  [meas : MeasurableSpace X]
  [points : MeasurableSingletonClass X]
  w : X → ℝ
  positive : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  word : X → List A

attribute [instance] Draw.finite Draw.live Draw.meas Draw.points

namespace Draw
omit [Fintype A]
variable (p : Draw A)

def ν : Measure p.X := Line.Iid.law p.w

instance probability : IsProbabilityMeasure p.ν :=
  Line.Iid.probability_law p.w p.positive p.total

theorem weight (i : p.X) : p.ν.real {i} = p.w i := Line.Iid.letter p.w p.positive i

def avg (g : List A → ℝ) := ∑ i, p.w i * g (p.word i)

theorem avg_le {g : List A → ℝ} (h : ∀ i, g (p.word i) ≤ b) : p.avg g ≤ b := by
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (p.positive i).le)).trans_eq ?_
  rw [←Finset.sum_mul,p.total,one_mul]

def unit (A : Type*) : Draw A where
  X := Unit
  w _ := 1
  positive _ := zero_lt_one
  total := by simp
  word _ := []

def chain (q : p.X → Draw A) : Draw A where
  X := Σ i, (q i).X
  points := by
    constructor
    intro x
    apply (MeasurableSpace.measurableSet_iInf
      (m := fun i => (q i).meas.map (Sigma.mk (β := fun j => (q j).X) i))).mpr
    intro i
    exact (Set.toFinite ((Sigma.mk (β := fun j => (q j).X) i) ⁻¹' {x})).measurableSet
  live := ⟨⟨Classical.arbitrary p.X,Classical.arbitrary _⟩⟩
  w z := p.w z.1 * (q z.1).w z.2
  positive z := mul_pos (p.positive _) ((q z.1).positive _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Draw.total,mul_one]
  word z := (p.word z.1) ++ ((q z.1).word z.2)

def append (q : Draw A) : Draw A where
  X := p.X × q.X
  w z := p.w z.1 * q.w z.2
  positive z := mul_pos (p.positive _) (q.positive _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Draw.total,mul_one]
  word z := (p.word z.1) ++ (q.word z.2)

@[simp] theorem avg_unit (g : List A → ℝ) : (unit A).avg g = g ([]) := by
  simp [avg,unit]

theorem avg_chain (q : p.X → Draw A) (g : List A → ℝ) :
    (p.chain q).avg g = ∑ i, p.w i * (q i).avg (fun V => g ((p.word i) ++ V)) := by
  rw [avg]
  change (∑ z : Σ i, (q i).X, p.w z.1 * (q z.1).w z.2 *
    g ((p.word z.1) ++ ((q z.1).word z.2))) = _
  rw [Fintype.sum_sigma]
  simp only [avg,Finset.mul_sum,mul_assoc]

theorem avg_append (q : Draw A) (g : List A → ℝ) :
    (p.append q).avg g = p.avg (fun U => q.avg (fun V => g (U ++ V))) := by
  rw [avg]
  change (∑ z : p.X × q.X, p.w z.1 * q.w z.2 *
    g ((p.word z.1) ++ (q.word z.2))) = _
  rw [Fintype.sum_prod_type]
  simp only [avg,Finset.mul_sum,mul_assoc]


def separated (φ : A → ℂ → ℂ) (I : Set ℂ) :=
  ∀ i j, ∀ x ∈ I, ∀ y ∈ I, RealMultipliers.word φ (p.word i) x = RealMultipliers.word φ (p.word j) y → i = j

end Draw

def loss (φ : A → ℂ → ℂ) (I : Set ℂ) (u : List A) := sInf (Shield.cost φ u '' I)

def toll (d : Disks.Ground F K D I V i r) := Pressure.bits d.data.maximum

def charge (d : Disks.Ground F K D I V i r) (u : List A) := loss φ I u + toll d

structure Sep (d : Disks.Ground F K D I V i r) (a : ℝ) extends Draw A where
  steep : ∀ i, 1 ≤ loss φ I (word i)
  pay : ∀ i, w i ≤ tolerance (a * charge d (word i))
  gap : ∀ i j, i ≠ j → ∀ x ∈ I, ∀ y ∈ I,
    tolerance (loss φ I (word i)) ≤ dist (run (word i) x) (run (word j) y)

end Split

end CutOverlaps.History.Sets
