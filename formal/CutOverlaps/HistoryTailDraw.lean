import CutOverlaps.HistoryTailScale
import CutOverlaps.IidFormula

/-! A finite draw of original products. The record alphabet is retained
before forgetting the spelling. This allows one draw after another,
including draws depending on the current stopped prefix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

structure Draw (G : Generators σ) where
  A : Type
  [finite : Fintype A]
  [live : Nonempty A]
  [meas : MeasurableSpace A]
  [points : MeasurableSingletonClass A]
  w : A → ℝ
  positive : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  piece : A → Piece G

attribute [instance] Draw.finite Draw.live Draw.meas Draw.points

namespace Draw
variable (p : Draw G)

def ν : Measure p.A := Line.Iid.law p.w

instance probability : IsProbabilityMeasure p.ν :=
  Line.Iid.probability_law p.w p.positive p.total

theorem weight (i : p.A) : p.ν.real {i} = p.w i := Line.Iid.letter p.w p.positive i

def avg (g : Piece G → ℝ) := ∑ i, p.w i * g (p.piece i)

theorem avg_le {g : Piece G → ℝ} (h : ∀ i, g (p.piece i) ≤ b) : p.avg g ≤ b := by
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (p.positive i).le)).trans_eq ?_
  rw [←Finset.sum_mul,p.total,one_mul]

def unit (G : Generators σ) : Draw G where
  A := Unit
  w _ := 1
  positive _ := zero_lt_one
  total := by simp
  piece _ := Piece.empty G

def chain (q : p.A → Draw G) : Draw G where
  A := Σ i, (q i).A
  points := by
    constructor
    intro x
    apply (MeasurableSpace.measurableSet_iInf
      (m := fun i => (q i).meas.map (Sigma.mk (β := fun j => (q j).A) i))).mpr
    intro i
    exact (Set.toFinite ((Sigma.mk (β := fun j => (q j).A) i) ⁻¹' {x})).measurableSet
  live := ⟨⟨Classical.arbitrary p.A,Classical.arbitrary _⟩⟩
  w z := p.w z.1 * (q z.1).w z.2
  positive z := mul_pos (p.positive _) ((q z.1).positive _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Draw.total,mul_one]
  piece z := (p.piece z.1).join ((q z.1).piece z.2)

def append (q : Draw G) : Draw G where
  A := p.A × q.A
  w z := p.w z.1 * q.w z.2
  positive z := mul_pos (p.positive _) (q.positive _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Draw.total,mul_one]
  piece z := (p.piece z.1).join (q.piece z.2)

@[simp] theorem avg_unit (g : Piece G → ℝ) : (unit G).avg g = g (Piece.empty G) := by
  simp [avg,unit]

theorem avg_chain (q : p.A → Draw G) (g : Piece G → ℝ) :
    (p.chain q).avg g = ∑ i, p.w i * (q i).avg (fun V => g ((p.piece i).join V)) := by
  rw [avg]
  change (∑ z : Σ i, (q i).A, p.w z.1 * (q z.1).w z.2 *
    g ((p.piece z.1).join ((q z.1).piece z.2))) = _
  rw [Fintype.sum_sigma]
  simp only [avg,Finset.mul_sum,mul_assoc]

theorem avg_append (q : Draw G) (g : Piece G → ℝ) :
    (p.append q).avg g = p.avg (fun U => q.avg (fun V => g (U.join V))) := by
  rw [avg]
  change (∑ z : p.A × q.A, p.w z.1 * q.w z.2 *
    g ((p.piece z.1).join (q.piece z.2))) = _
  rw [Fintype.sum_prod_type]
  simp only [avg,Finset.mul_sum,mul_assoc]

def separated := ∀ i j x y, (p.piece i).act x = (p.piece j).act y → i = j

theorem separated_append {p q : Draw G} (hp : p.separated) (hq : q.separated) :
    (p.append q).separated := by
  rintro ⟨i,s⟩ ⟨j,t⟩ x y h
  change (p.piece i).act ((q.piece s).act x) = (p.piece j).act ((q.piece t).act y) at h
  obtain rfl := hp i j _ _ h
  obtain rfl := hq s t _ _ ((p.piece i).cancel h)
  rfl

end Draw

structure Sep (D : Distortion.Data G.map Line.segment) (a : ℝ) extends Draw G where
  steep : ∀ i, 1 ≤ (piece i).cost
  pay : ∀ i, w i ≤ tolerance (a * charge D (piece i))
  gap : ∀ i j, i ≠ j → ∀ x y : unitInterval,
    tolerance (piece i).cost ≤ dist ((piece i).act x) ((piece j).act y)

end CutOverlaps.History.Tail
