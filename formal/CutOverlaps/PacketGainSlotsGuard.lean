import CutOverlaps.PacketGainSlotsAverage

/-! Reduction of the guard estimate to iid inserted words with
all exterior records and old templates fixed, including the last
guard. The row of targets is kept separate throughout. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open SlotLaw Line CollisionSum
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))
local notation "D" => s.E × Word t.T m
local notation "F" => Word S.A (m*o.slots)
local notation "R" => s.E × Word o.A m
local notation "X" => Scale.Support G.family.system n

def fill : D × F ≃ R where
  toFun z := (z.1.1,t.batch m (z.1.2,z.2))
  invFun a := ((a.1,((t.batch m).symm a.2).1),((t.batch m).symm a.2).2)
  left_inv := by
    rintro ⟨⟨e,x⟩,w⟩
    simp
  right_inv := by
    rintro ⟨e,v⟩
    simp

def templateWeight (z : D) : ℝ :=
  s.ν.real {z.1} * ∏ i, t.mass (z.2 i)

theorem template_total : ∑ z : D, s.templateWeight r t z = 1 := by
  have one : ∑ e : s.E, s.ν.real {e} = 1 := by simp
  have templates : ∑ x : Word t.T m, (∏ i, t.mass (x i)) = 1 :=
    wordLaw_total t.total m
  rw [Fintype.sum_prod_type]
  simp only [templateWeight,← Finset.mul_sum,templates,mul_one,one]

theorem fill_weight (z : D) (v : F) :
    (Q).prior T (s.fill (m := m) r t (z,v)) = s.templateWeight r t z * Iid.weight S.ν v := by
  letI := row_prob o m
  have mp := s.joint r analytic h law hn hm
  have e := mp.measureReal_preimage
    (measurableSet_singleton (s.fill (m := m) r t (z,v))).nullMeasurableSet
  refine e.trans ?_
  change (s.ν.prod (Clock.row o m)).real {(z.1,t.batch m (z.2,v))} = _
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod,t.batch_weight,templateWeight,mul_assoc]

theorem all_guards {B : Type} {A : Type} (z : Row R k → Row X k → B)
    (v : X → A) {b : ℝ} {x y : Row X k}
    (each : ∀ d : Row D k, guardWitness (wordLaw (Iid.weight S.ν (n := m*o.slots)) k)
      (fun u => z (fun i => s.fill (m := m) r t (d i,u i))) v b x y) :
    guardWitness (wordLaw ((Q).prior T) k) z v b x y := by
  apply row_guards (s.fill (m := m) r t) (s.fill_weight r analytic h law hn hm t) _ _ each
  · exact fun _ => mul_nonneg measureReal_nonneg (Finset.prod_nonneg (fun _ _ => t.nonneg _))
  exact s.template_total r t

end ThreeSegment
end DistinctPressure.PacketGain
