import CutOverlaps.IntervalSystem
import CutOverlaps.LineAngleBound

/-! The original slopes and deviations of a common bi-Lipschitz coordinate. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Line.Obstruction
open Components Dictionary Angles TestGeometry Geometric Phase

variable {A : Type*} {f : A → ℝ → ℝ} [Fintype A] [Nonempty A]

/-- The normalization in Chart.frame, retaining that no slope changes. -/
theorem normalize (q : Chart f) : ∃ r : Frame f, r.m = q.m := by
  obtain ⟨b,_,big⟩ := Finset.exists_max_image Finset.univ
    (fun i => |q.h (f i 0) - q.h 0| / (1 - |q.m i|)) Finset.univ_nonempty
  let B := 1 + |q.h (f b 0) - q.h 0| / (1 - |q.m b|)
  have large : 1 ≤ B :=
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (sub_nonneg.mpr (q.size b).2.le))
  have pb : 0 < B := zero_lt_one.trans_le large
  let g (x : ℝ) := (q.h x - q.h 0) / B
  have distance (x y : ℝ) : dist (g x) (g y) = dist (q.h x) (q.h y) / B := by
    simp only [g,Real.dist_eq,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos pb]
  have largeC := le_mul_of_one_le_right q.pos.le large
  refine ⟨⟨⟨g,q.m,q.size,q.C * B,mul_pos q.pos pb,?_,?_,?_⟩,?_,?_⟩,rfl⟩
  · intro x y hx hy
    rw [distance]
    exact (div_le_self dist_nonneg large).trans
      ((q.upper hx hy).trans (mul_le_mul_of_nonneg_right largeC dist_nonneg))
  · intro x y hx hy
    rw [distance,mul_assoc,mul_div_cancel₀ _ pb.ne']
    exact q.lower hx hy
  · intro i x hx
    simp only [g,←sub_div,sub_sub_sub_cancel_right,sub_self,sub_zero,q.affine i x hx,mul_div_assoc]
  · simp [g]
  intro i
  have h : |q.h (f i 0) - q.h 0| / (1 - |q.m i|) ≤ B :=
    (big i (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
  rw [div_le_iff₀ (sub_pos.mpr (q.size i).2)] at h
  change |(q.h (f i 0) - q.h 0) / B| + |q.m i| ≤ 1
  rw [abs_div,abs_of_pos pb,←le_sub_iff_add_le,div_le_iff₀ pb]
  exact h.trans_eq (mul_comm _ _)

omit [Fintype A] [Nonempty A] in
def slope (q : Chart f) (n : ℕ) (w : Path A) :=
  ∏ j ∈ Finset.range n, |q.m (w j)|

def deviation (q : Chart f) (n : ℕ) (w : Path A) (x : ℝ) :=
  (Real.log |deriv (composeMaps f n w) x| - Real.log (slope q n w)) / Real.log 2

omit [Fintype A] [Nonempty A] in
theorem as_frame (q : Chart f) (b : Frame f) (same : b.m = q.m)
    (n : ℕ) (w : Path A) (x : ℝ) :
    deviation q n w x = b.deviation n w x / Real.log 2 := by
  rw [deviation,Frame.deviation,RatioMark.ratio_word,Real.norm_eq_abs]
  change _ = (Real.log _ - Real.log (∏ j ∈ Finset.range n, |b.m (w j)|)) / Real.log 2
  rw [same]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem deviation_bound (sys : Interval f) (q : Chart f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ range (point f), ∀ (m k : ℕ) (u v : Path A),
      |deviation q m u x - deviation q k v x| ≤
        C * dist (composeMaps f m u x) (composeMaps f k v x) := by
  obtain ⟨b,same⟩ := normalize q
  obtain ⟨r,_,_⟩ := Realized.unit_interval sys.forward sys.analytic sys.slope
  have upper : ∀ i, ∀ x ∈ segment, ‖deriv (f i) x‖ < 1 :=
    fun i x hx => by rw [Real.norm_eq_abs]; exact (sys.slope i x hx).2
  obtain ⟨d⟩ := Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward sys.analytic upper
  refine ⟨d.rate / Real.log 2,div_nonneg d.rate_nonneg log_two_pos.le,?_⟩
  rintro _ ⟨y,rfl⟩ m k u v
  rw [point_eq r,as_frame q b same,as_frame q b same,←sub_div,abs_div,
    abs_of_pos log_two_pos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (b.location d r y m k u v) log_two_pos.le

end CutOverlaps.Line.Obstruction
end

/-! Finite spelling laws may assign zero mass to some words. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Line.Obstruction
open Components Dictionary Angles TestGeometry Geometric Phase

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem supported {s : Set Ω} (hs : 0 < μ.real s) :
    ∃ x ∈ s, 0 < μ.real {x} := by
  by_contra! h
  have small (x : s) : μ {(x:Ω)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (h x x.property) measureReal_nonneg)
  have cover : s ⊆ ⋃ x : s, {(x:Ω)} := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
  have zero := measure_mono_null cover (measure_iUnion_null small)
  exact hs.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr zero)

open Cells in
/-- Conditional lists need only cover the positive support of each row. -/
theorem support_price {X Y : Cells Ω} {q : ℕ} (hq : 0 < q)
    (lists : ∀ U ∈ Y.parts, ∃ t : Finset (Set Ω), t.card ≤ q ∧
      ∀ y ∈ U, 0 < μ.real {y} → X.atPoint y ∈ t) :
    entropy μ univ X Y ≤ bits (1/q) := by
  have mD : MeasurableSet (univ : Set Ω) := MeasurableSet.univ
  refine le_trans (b := μ.real univ * bits (1/q)) ?_ (by rw [probReal_univ,one_mul])
  rw [entropy,
    Y.integral_sum μ mD (score_integrable μ _ _ _),←Y.mass_sum μ mD, Finset.sum_mul]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨t,bound,cover⟩ := lists U hU
  rw [own_row μ X Y mD hU]
  let pred := fun V : Set Ω => if V ∈ t then 1/(q:ℝ) else 0
  have seen (V : Set Ω) (hV : V ∈ X.parts) (p : 0 < μ.real ((univ ∩ U) ∩ V)) : V ∈ t := by
    obtain ⟨x,hx,pos⟩ := supported μ p
    rw [←X.eq_of_mem hV hx.2]
    exact cover x hx.1.2 pos
  have total := X.mass_sum μ (mD.inter (Y.part_meas hU))
  have a := gibbs_row X.parts (q := pred) (fun _ _ => measureReal_nonneg) total
    (fun V _ => by unfold pred; split <;> positivity)
    (uniform_mass hq X.parts bound)
    (fun V hV hp => by unfold pred; rw [if_pos (seen V hV hp)]; positivity)
  refine a.trans_eq ?_
  rw [←total,Finset.sum_mul]
  refine Finset.sum_congr rfl fun V hV => ?_
  rcases (show 0 ≤ μ.real ((univ ∩ U) ∩ V) from measureReal_nonneg).eq_or_lt with z|p
  · rw [←z,zero_mul,zero_mul]
  simp only [pred,if_pos (seen _ hV p)]

end CutOverlaps.Line.Obstruction
end

/-! Real levels for the log-derivative reading at a single point. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Line.Obstruction
open Components Dictionary Angles TestGeometry Geometric Phase

variable {A : Type*} {f : A → ℝ → ℝ} [Fintype A] [Nonempty A]

variable [MeasurableSpace A] [MeasurableSingletonClass A] {m C : ℕ}
    (x L : ℝ) (label : Cells (Word A m))

def sample (f : A → ℝ → ℝ) (x L : ℝ) (u : Word A m) : ℝ :=
  (2:ℝ)^L * (Real.log |deriv (product f u) x| / Real.log 2)

def tile (f : A → ℝ → ℝ) (x L : ℝ) (m : ℕ) : Cells (Word A m) :=
  Cells.byLabel (fun u => ⌊sample f x L u⌋) (fun _ => .of_discrete) (finite_range _)

private theorem round_le {s t : ℝ} (h : s ≤ t + (C:ℝ)) : ⌊s⌋ ≤ ⌊t⌋ + (C:ℤ) := by
  rw [← Int.floor_add_intCast, Int.cast_natCast]
  exact Int.floor_mono h

def guess (q : Chart f) (v : Word A m) (counts : A → Fin (m+1)) :=
  (2:ℝ)^L * (deviation q m (extend v) x +
    Real.log (∏ i, |q.m i| ^ (counts i).val) / Real.log 2)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem error (q : Chart f) (u v : Word A m)
    (close : |deviation q m (extend u) x - deviation q m (extend v) x| ≤
      C * dist (product f u x) (product f v x))
    (tight : dist (product f u x) (product f v x) ≤ (2:ℝ)^(-L)) :
    |sample f x L u - guess x L q v (Similarity.tally m (extend u))| ≤ C := by
  have bound := close.trans (mul_le_mul_of_nonneg_left tight (Nat.cast_nonneg _))
  have e : |sample f x L u - guess x L q v (Similarity.tally m (extend u))| =
      (2:ℝ)^L * |deviation q m (extend u) x - deviation q m (extend v) x| := by
    rw [sample,guess,←Similarity.scalars (fun i => |q.m i|),←mul_sub,abs_mul,
      abs_of_pos (by positivity : 0 < (2:ℝ)^L)]
    congr 2
    unfold deviation slope product
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (2:ℝ)^L)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add (by norm_num : 0 < (2:ℝ)),add_neg_cancel,
    Real.rpow_zero,mul_one]

def close (f : A → ℝ → ℝ) (x L : ℝ) (μ : Measure (Word A m))
    (label : Cells (Word A m)) : Prop :=
  ∀ u v : Word A m, u ∈ label.atPoint v → 0 < μ.real {u} → 0 < μ.real {v} →
    dist (product f u x) (product f v x) ≤ (2:ℝ)^(-L)

variable (μ : Measure (Word A m)) [IsProbabilityMeasure μ]

theorem bill (q : Chart f)
    (control : ∀ u v : Path A, |deviation q m u x - deviation q m v x| ≤
      C * dist (composeMaps f m u x) (composeMaps f m v x))
    (tight : close f x L μ label) :
    Cells.entropy μ univ (tile f x L m) label ≤
      (Fintype.card A : ℝ) * (Real.log (m+1) / Real.log 2) + Real.log (2*C+1) / Real.log 2 := by
  have positive : 0 < Fintype.card ((A → Fin (m+1)) × Fin (2*C+1)) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    positivity
  refine (support_price μ (X:=tile f x L m) (Y:=label) positive ?_).trans_eq ?_
  swap
  · rw [bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    push_cast
    rw [one_div,Real.log_inv,neg_neg,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      add_div,mul_div_assoc]
  intro U hU
  by_cases live : ∃ v ∈ U, 0 < μ.real {v}
  · obtain ⟨v,hv,pv⟩ := live
    let z := fun a => ⌊guess x L q v a⌋
    let S (e : (A → Fin (m+1)) × Fin (2*C+1)) :=
      {u : Word A m | ⌊sample f x L u⌋ = z e.1 + (e.2.val:ℤ) - C}
    refine ⟨Finset.univ.image S,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    intro u hu pu
    let a := Similarity.tally m (extend u)
    have same : u ∈ label.atPoint v := by rw [label.eq_of_mem hU hv]; exact hu
    have h := error x L q u v (control _ _) (tight u v same pu pv)
    have low' := (abs_le.mp h).1
    have high' := (abs_le.mp h).2
    have hi : ⌊sample f x L u⌋ ≤ z a + C := round_le (by dsimp only [z,a]; linarith only [low',high'])
    have lo : z a ≤ ⌊sample f x L u⌋ + C := round_le (by dsimp only [z,a]; linarith only [low',high'])
    let k : Fin (2*C+1) := ⟨(⌊sample f x L u⌋ + C - z a).toNat,by omega⟩
    have eq : ⌊sample f x L u⌋ = z a + (k.val:ℤ) - C := by dsimp only [k]; omega
    refine Finset.mem_image.mpr ⟨(a,k),Finset.mem_univ _,?_⟩
    change {w : Word A m | ⌊sample f x L w⌋ = z a + (k.val:ℤ) - C} =
      {w : Word A m | ⌊sample f x L w⌋ = ⌊sample f x L u⌋}
    rw [eq]
  exact ⟨∅,by simp,fun u hu pu => (live ⟨u,hu,pu⟩).elim⟩

end CutOverlaps.Line.Obstruction
end

/-! The two conclusions for the original slopes, with only the given single-point diameter assumption. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.Line.Obstruction
open Components Dictionary Angles TestGeometry Geometric Phase

variable {A : Type*} {f : A → ℝ → ℝ} [Fintype A] [Nonempty A]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The point, spelling law, spelling label and real precision are
all chosen after the two constants. Only atoms of positive mass matter. -/
theorem fixed_point (sys : Interval f) (q : Chart f) :
    ∃ C : ℕ, ∀ x ∈ range (point f),
      (∀ (m k : ℕ) (u v : Path A),
        |deviation q m u x - deviation q k v x| ≤
          C * dist (composeMaps f m u x) (composeMaps f k v x)) ∧
      ∀ (m : ℕ) (L : ℝ) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
        (label : Cells (Word A m)), close f x L μ label →
          Cells.entropy μ univ (tile f x L m) label ≤
            (Fintype.card A : ℝ) * (Real.log (m+1) / Real.log 2) +
              Real.log (2*C+1) / Real.log 2 := by
  obtain ⟨K,_,control⟩ := deviation_bound sys q
  obtain ⟨C,large⟩ := exists_nat_ge K
  refine ⟨C,?_⟩
  intro x hx
  have bound (m k : ℕ) (u v : Path A) := (control x hx m k u v).trans
    (mul_le_mul_of_nonneg_right large dist_nonneg)
  exact ⟨bound,fun m L μ _ label => bill x L label μ q (bound m m)⟩

end CutOverlaps.Line.Obstruction
end
