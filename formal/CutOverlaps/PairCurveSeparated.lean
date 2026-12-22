import CutOverlaps.PairCurveMetric

/-! Stopped-prefix estimates on any compact set. After the last
prefix use equal-length words i iⁿ and j iⁿ, centred at 0 and
f j 0. No global real interval or second fixed point is needed. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

open Continuations Step

structure Variation (q : Scalar f Z) where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  high : 0 < hi
  bounds : ∀ {m} (W : Word A m), ∀ x ∈ Z, ∀ y ∈ Z,
    lo * dist x y ≤ |q.signal W x-q.signal W y| ∧
    |q.signal W x-q.signal W y| ≤ hi * dist x y

theorem size_bound (v : Word A n) (hx : x ∈ Z) :
    size f Z v ≤ d.maximum * ‖deriv (product f v) x‖ := by
  apply csSup_le ((show Z.Nonempty from ⟨_,hx⟩).image _)
  rintro _ ⟨y,hy,rfl⟩
  exact (d.derivatives n (extend v) hx hy).upper

theorem secants (v : Word A n) (hx : x ∈ Z) (hy : y ∈ Z) :
    (size f Z v / (d.maximum*d.maximum)) * dist x y ≤ dist (product f v x) (product f v y) ∧
    dist (product f v x) (product f v y) ≤ d.maximum * size f Z v * dist x y := by
  have pos := zero_lt_one.trans_le d.large
  obtain ⟨upper,lower⟩ := d.bilipschitz n (extend v) hy hx
  refine ⟨?_,upper.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scale_point d (extend v) n hy) pos.le) dist_nonneg)⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' (mul_pos pos pos),mul_assoc]
  refine (mul_le_mul_of_nonneg_right (size_bound d v hy) dist_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left lower pos.le

variable {q : Scalar f Z} (v : Variation q)

theorem Variation.comparison (W : Word A m) (P : Word A n)
    (hx : x ∈ Z) (hy : y ∈ Z) :
    let value := |q.signal W (product f P x)-q.signal W (product f P y)|
    (v.lo / (d.maximum*d.maximum) * dist x y) * size f Z P ≤ value ∧
    value ≤ (v.hi * d.maximum * dist x y) * size f Z P := by
  obtain ⟨a,b⟩ := secants d P hx hy
  obtain ⟨lo,hi⟩ := v.bounds W _ (forward d P hx) _ (forward d P hy)
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left a v.pos.le).trans lo)
    exact le_of_eq (by ring)
  refine (hi.trans (mul_le_mul_of_nonneg_left b v.high.le)).trans_eq ?_
  ring

def continuation (i j : A) (l : ℕ) : Word A (1+l) :=
  Fin.append (fun _ : Fin 1 => j) (fun _ : Fin l => i)

variable {i j : A} (origin : (0:𝕜) ∈ Z) (fixed : f i 0 = 0)

include origin fixed in
theorem approach (j : A) (l : ℕ) (hx : x ∈ Z) :
    dist (product f (continuation i j l) x) (f j 0) ≤ radius d (1+l) := by
  have hit : product f (continuation i j l) 0 = f j 0 := by
    rw [continuation,product_append,product_one,product_repeat,Function.comp_apply,
      Function.iterate_fixed fixed]
  rw [←hit]
  exact cylinder_bound d _ hx origin

include origin fixed in
theorem Variation.approx (j : A) (W : Word A m) (P : Word A n)
    {ξ : ℝ} (small : v.hi * d.maximum * radius d (1+l) ≤ ξ) :
    ∀ t ∈ Z, |q.signal W (product f P (product f (continuation i j l) t)) -
      q.signal W (product f P (f j 0))| ≤ ξ * size f Z P := by
  intro t ht
  have upper := (v.comparison d W P (forward d (continuation i j l) ht) (d.forward j origin)).2
  have pos := (scale_bounds d ⟨_,origin⟩ (extend P) n).1
  have bound := approach d origin fixed j l ht
  exact upper.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left bound (mul_nonneg v.high.le (zero_le_one.trans d.large))).trans
      small) pos.le)

include d v origin fixed in
theorem Variation.separated (moves : f j 0 ≠ 0) : q.Separated := by
  have ne : f j 0 ≠ f i 0 := by rwa [fixed]
  have sep := dist_pos.mpr ne
  have pos := zero_lt_one.trans_le d.large
  refine ⟨v.lo / (d.maximum*d.maximum) * dist (f j 0) (f i 0),
    v.hi * d.maximum * dist (f j 0) (f i 0),
    mul_pos (div_pos v.pos (mul_pos pos pos)) sep,mul_pos (mul_pos v.high pos) sep,?_⟩
  intro ξ hξ
  have tiny := tendsto_pow_atTop_nhds_zero_of_lt_one d.small.1.le d.small.2
  have tail : Tendsto (fun l => v.hi * d.maximum * radius d (1+l)) atTop (𝓝 0) := by
    simpa only [radius,add_comm 1,Function.comp_def,zero_mul,mul_zero] using
      (((tiny.comp (tendsto_add_atTop_nat 1)).mul_const (diam Z)).const_mul (v.hi*d.maximum))
  obtain ⟨l,hl⟩ := (tail.eventually (gt_mem_nhds hξ)).exists
  refine ⟨1+l,continuation i i l,continuation i j l,?_⟩
  intro m n W P
  have pair := v.comparison d W P (d.forward j origin) (d.forward i origin)
  exact ⟨_,_,pair.1,pair.2,v.approx d origin fixed i W P hl.le,
    v.approx d origin fixed j W P hl.le⟩

end CutOverlaps.Curve
