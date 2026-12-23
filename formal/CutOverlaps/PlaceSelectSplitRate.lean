import CutOverlaps.PlaceSelectSplitGrid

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

def reach (d : Disks.Ground F K D I V i r) : ℕ :=
  Nat.find (pow_unbounded_of_one_lt (2*d.C*d.data.maximum) (by norm_num : (1:ℝ)<2))

theorem reach_bound (d : Disks.Ground F K D I V i r) :
    2*d.C*d.data.maximum < (2:ℝ)^reach d :=
  Nat.find_spec (pow_unbounded_of_one_lt _ (by norm_num : (1:ℝ)<2))

theorem span (d : Disks.Ground F K D I V i r) (U : List A) (hx : x ∈ I) (hy : y ∈ I)
    (high : ↑(n+reach d : ℕ) ≤ loss φ I U) : dist (run U x) (run U y) ≤ period n := by
  refine (diameter d U hx hy).trans ?_
  exact (mul_le_mul (reach_bound d).le (tolerance_anti high) (tolerance_pos _).le
    (by positivity)).trans (Locate.pay (by omega))

theorem twice_lt {u : ℝ} (le : u+1 < n) : 2*period n < tolerance u := by
  have h : (2:ℝ)*period n = tolerance ((n:ℝ)-1) := by
    simpa only [pow_one,Nat.cast_one] using (tolerance_cost 1 (n:ℝ))
  rw [h]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg (by linarith))

namespace Sep
variable (p : Sep d a)

def skip : ℕ := ⌈p.extra+2*toll d⌉₊+2

theorem slack : p.extra+2*toll d+1 < (p.skip:ℝ) := by
  unfold skip
  push_cast
  linarith only [Nat.le_ceil (p.extra+2*toll d)]

def bound := p.rate * ((p.skip:ℝ)+reach d) + 2*three

theorem level_upper (n : ℕ) : level p.law n ≤ (p.stop (n+reach d)).info + 2*three := by
  let m := n+reach d
  let q := p.stop m
  have mp := Draw.preserved d.base.core p.law q (p.stop_fixed m)
  rw [←Draw.price,←record q.ν p.law]
  refine charge_level d.base.core.compact mp ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change j = i at h
  subst j
  exact span d (q.word i) (interior_subset (d.base.sub x.property))
    (interior_subset (d.base.sub y.property)) (p.cost m i).1

theorem level_lower (gap : n+p.extra+2*toll d+1 < (m:ℝ)) :
    (p.stop n).info ≤ level p.law m := by
  let q := p.stop n
  have mp := Draw.preserved d.base.core p.law q (p.stop_fixed n)
  rw [←Draw.price,←record q.ν p.law,level,←Tail.pull mp]
  apply Tail.H_mono
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change j = i
  by_contra ne
  have low := p.stop_gap n i j (Ne.symm ne) (interior_subset (d.base.sub x.property))
    (interior_subset (d.base.sub y.property))
  have high := Lens.square_close ((bins_eq d.base.core.compact m
    (act d.base.core (q.word i) x) (act d.base.core (q.word j) y)).mp h).symm
  exact (twice_lt gap).not_ge (low.trans high)

theorem level_rate (pos : 0 ≤ a) (n : ℕ) : |level p.law n - p.rate*n| ≤ p.bound := by
  have nn := pos.trans (p.rate_ge pos)
  have le : p.extra+toll d ≤ p.skip := by linarith only [p.slack,toll_nn d]
  unfold bound
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · have high := p.level_upper n
    have top := (p.stop_interval pos (n+reach d)).2
    rw [Nat.cast_add] at top
    linarith only [high,top,mul_le_mul_of_nonneg_left le nn]
  have nr := mul_nonneg nn (Nat.cast_nonneg (reach d) (α := ℝ))
  by_cases enough : p.skip ≤ n
  · have close : ((n-p.skip:ℕ):ℝ) + p.extra + 2*toll d + 1 < n := by
      rw [Nat.cast_sub enough]
      linarith only [p.slack]
    have h := (p.stop_interval pos (n-p.skip)).1.trans (p.level_lower close)
    rw [Nat.cast_sub enough] at h
    linarith only [h,three_nonneg,nr]
  have h : 0 ≤ level p.law n := entropy_nonneg _ MeasurableSet.univ _ _
  have cmp : (n:ℝ) ≤ p.skip := Nat.cast_le.mpr (lt_of_not_ge enough).le
  linarith only [h,mul_le_mul_of_nonneg_left cmp nn,three_nonneg,nr]

end Sep
end Split

end CutOverlaps.History.Sets
