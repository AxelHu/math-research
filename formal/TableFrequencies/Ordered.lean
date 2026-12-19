import TableFrequencies.Bridge
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max

/-! Realization by an integer cut follows from the order of the individual
tests. No a priori separating vector or choice of a maximizing corner is needed. -/

namespace TableFrequencies.Grid

open Finset

def key (d : Point → ℤ) (v : Point) (k : ℤ) := d v - 20000001*k

def Ordered (d a : Point → ℤ) : Prop :=
  (∀ v, Small v → 0 ≤ a v) ∧
  ∀ v w, Small v → Small w → ∀ k l : ℤ, 0 ≤ k → k ≤ 20 → 0 ≤ l → l ≤ 20 →
    key d v k ≤ key d w l → a w ≤ l → a v ≤ k

theorem realize_row {a d : Point → ℤ} (h : Ordered d a)
    (hd : ∀ v, Small v → -1500000000 ≤ d v ∧ d v ≤ 1500000000) :
    ∃ t : ℤ, t ≤ 3000000000 ∧ ∀ v, Small v → Tests t (d v) (a v) := by
  classical
  let good (t : ℤ) := ∀ v, Small v → ∀ k : ℤ, 0 ≤ k → k ≤ 20 →
    key d v k ≤ t → a v ≤ k
  let s := (Icc (-3000000000 : ℤ) 3000000000).filter good
  have hmin : (-3000000000 : ℤ) ∈ s := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by decide⟩,?_⟩
    intro v hv k hk hk' he
    have hlow := (hd v hv).1
    unfold key at he
    omega
  have hn : s.Nonempty := ⟨_,hmin⟩
  have hmax := mem_filter.mp (s.max'_mem hn)
  refine ⟨s.max' hn,(mem_Icc.mp hmax.1).2,?_⟩
  intro w hw
  refine ⟨h.1 w hw,?_⟩
  intro l hl hl'
  constructor
  · intro her
    have hmem : key d w l ∈ s := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ?_,?_⟩
      · have hb := hd w hw
        unfold key
        omega
      · intro v hv k hk hk' he
        exact h.2 v w hv hw k l hk hk' hl hl' he her
    exact s.le_max' _ hmem
  · exact hmax.2 w hw l hl hl'

def OrderedRows (f : Point → Point) : Prop :=
  Ordered (fun v => (row v).x) (fun v => (f v).x) ∧
  Ordered (fun v => (row v).y) (fun v => (f v).y) ∧
  Ordered (fun v => (row v).z) (fun v => (f v).z)

theorem row_bounds {v : Point} (h : Small v) :
    (-1500000000 ≤ (row v).x ∧ (row v).x ≤ 1500000000) ∧
    (-1500000000 ≤ (row v).y ∧ (row v).y ≤ 1500000000) ∧
    (-1500000000 ≤ (row v).z ∧ (row v).z ≤ 1500000000) := by
  unfold Small at h
  simp only [row]
  omega

theorem realize_ordered {f : Point → Point} (h : OrderedRows f) :
    ∃ u, Below u top ∧ Realizes u f := by
  obtain ⟨x,hx,tx⟩ := realize_row h.1 (fun _ hv => (row_bounds hv).1)
  obtain ⟨y,hy,ty⟩ := realize_row h.2.1 (fun _ hv => (row_bounds hv).2.1)
  obtain ⟨z,hz,tz⟩ := realize_row h.2.2 (fun _ hv => (row_bounds hv).2.2)
  exact ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,fun v hv => ⟨tx v hv,ty v hv,tz v hv⟩⟩

theorem seven_from_order {f : Point → Point} (h : OrderedRows f)
    (hj : charge f origin ≤ 4)
    (hmin : ∀ v, Small v → charge f origin ≤ charge f v) :
    charge f origin ≤ 3 ∧ (winners (charge f origin) f).length ≤ 7 := by
  obtain ⟨u,hu,ht⟩ := realize_ordered h
  have ho : Small origin := by decide
  have hj' : 0 ≤ charge f origin := by
    have hx : 0 ≤ (f origin).x := h.1.1 origin ho
    have hy : 0 ≤ (f origin).y := h.2.1.1 origin ho
    have hz : 0 ≤ (f origin).z := h.2.2.1 origin ho
    unfold charge
    change 0 ≤ 2*0+0+0+(f origin).x+(f origin).y+(f origin).z
    omega
  exact seven_from_tests hu hj' hj ht rfl hmin

end TableFrequencies.Grid
