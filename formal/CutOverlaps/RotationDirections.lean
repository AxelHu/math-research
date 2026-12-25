import CutOverlaps.RotationFixed

/-! Inputs to the alternating refinements. Each initial label is
determined by the word. The same near-pair bound pays both the
moving and the fixed thresholds. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {w : ℕ → Ω → ℝ}

structure Data (W R : Cells Ω) (Y : J → Ω → ℝ) (X : T → Ω → ℝ)
    (offset : ℕ) (w : ℕ → Ω → ℝ) : Prop where
  start : W.refines R
  moving : ∀ j, W.Known (Y j)
  fixed : ∀ t, W.Known (X t)
  known : ∀ i, W.Known (w i)
  nn : ∀ i x, 0 ≤ w i x
  rangeY : fine Y R offset
  rangeX : fine X R offset
  paid : ∀ i (P : Cells Ω), P.refines R → fine Y P (offset+i) → fine X P (offset+i) →
    controlled Y P (offset+i) (w i) ∧ controlled X P (offset+i) (w i)

structure Stage (W R : Cells Ω) (Y : J → Ω → ℝ) (X : T → Ω → ℝ)
    (o i : ℕ) where
  base : Cells Ω
  read : W.refines base
  root : base.refines R
  rangeY : fine Y base (o+i)
  rangeX : fine X base (o+i)

variable [Fintype J] [Fintype T] (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ)

structure Layer {i : ℕ} (s : Stage W R Y X offset i) (w : ℕ → Ω → ℝ) where
  middle : Cells Ω
  price : Ω × Ω → ℝ
  target : Stage W R Y X offset (i+1)
  move : Valid μ W s.base middle (scaled Y (offset+i)) (w i) price
  fixed : Fixed.Receipt μ W R k middle X target.base (offset+i) (w i)

namespace Data

def initial (h : Data W R Y X offset w) : Stage W R Y X offset 0 :=
  ⟨R,h.start,fun _ => Subset.rfl,h.rangeY,h.rangeX⟩

def next (h : Data W R Y X offset w) {i : ℕ} (s : Stage W R Y X offset i) :
    Layer μ k s w := by
  refine Classical.choice ?_
  obtain ⟨payY,payX⟩ := h.paid i _ s.root s.rangeY s.rangeX
  obtain ⟨M,K,move⟩ := refine_level μ Y h.moving s.read (h.nn i)
    ((h.known i).integrable μ) s.rangeY payY
  have root := move.nest.trans s.root
  obtain ⟨B,fix⟩ := Fixed.choose_fixed μ W R k M X h.fixed move.read root
    (h.known i) (h.nn i) (s.rangeX.mono move.nest) (payX.mono move.nest)
  let t : Stage W R Y X offset (i+1) :=
    ⟨B,fix.read,fix.nest.trans root,move.next.mono fix.nest,fix.next⟩
  exact ⟨M,K,t,move,fix⟩

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! Alternate one moving and one fixed step, coarseing at the
specified precision. The threshold choices are made only once. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {w : ℕ → Ω → ℝ}
variable [Fintype J] [Fintype T]

namespace Data

def stage (h : Data W R Y X offset w) (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) :
    ∀ i, Stage W R Y X offset i :=
  Nat.rec h.initial (fun _ s => (h.next μ k s).target)

variable (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ)

def layer (h : Data W R Y X offset w) (i : ℕ) := h.next μ k (h.stage μ k i)

def coarse (h : Data W R Y X offset w) (i : ℕ) := (h.stage μ k i).base

def half (h : Data W R Y X offset w) (i : ℕ) := (h.layer μ k i).middle

def price (h : Data W R Y X offset w) (i : ℕ) := (h.layer μ k (i/2)).price

theorem initial_eq (h : Data W R Y X offset w) : h.coarse μ k 0 = R := rfl

theorem move (h : Data W R Y X offset w) (i : ℕ) :
    Valid μ W (h.coarse μ k i) (h.half μ k i) (scaled Y (offset+i)) (w i)
      (h.price μ k (2*i)) := by
  unfold price
  rw [Nat.mul_div_cancel_left i (by decide : 0 < 2)]
  exact (h.layer μ k i).move

theorem fix (h : Data W R Y X offset w) (i : ℕ) :
    Fixed.Receipt μ W R k (h.half μ k i) X (h.coarse μ k (i+1)) (offset+i) (w i) :=
  (h.layer μ k i).fixed

theorem cost (h : Data W R Y X offset w) {I : Type*} [Fintype I]
    (code : Copies.coded R X I) (d : ℕ) :
    k * (∑ i ∈ Finset.range d,
      entropy μ univ (h.coarse μ k (i+1)) (h.half μ k i)) ≤
      μ.real univ * ((Fintype.card I:ℝ) * (Real.log (k+1) / Real.log 2)) +
        Fixed.coefficient T k * (∑ i ∈ Finset.range d, ∫ z, w i z ∂μ) :=
  Fixed.total_cost μ W R k X code (h.coarse μ k) (h.half μ k) w offset d
    (fun i _ => (h.move μ k i).nest) (fun i _ => h.fix μ k i)

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! Double the indices to record moving and fixed cuts separately,
then keep the last reading unchanged after the chosen depth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


variable {Ω : Type*} [MeasurableSpace Ω] (B M : ℕ → Cells Ω) (d : ℕ)

def timeline (i : ℕ) :=
  if 2*d ≤ i then B d else if i % 2 = 0 then B (i/2) else M (i/2)

theorem even (i : ℕ) : timeline B M d (2*i) = B (min i d) := by
  by_cases last : d ≤ i
  · rw [timeline,if_pos (by omega),min_eq_right last]
  rw [timeline,if_neg (by omega),if_pos (by omega),min_eq_left (by omega)]
  congr 1
  omega

theorem before {i : ℕ} (hi : i ≤ d) : timeline B M d (2*i) = B i := by
  rw [even,min_eq_left hi]

theorem during {i : ℕ} (hi : i < d) : timeline B M d (2*i+1) = M i := by
  rw [timeline,if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem after {i : ℕ} (hi : i < d) : timeline B M d (2*i+1+1) = B (i+1) := by
  rw [show 2*i+1+1 = 2*(i+1) by omega,before B M d hi]

theorem padded {i : ℕ} (hi : 2*d ≤ i) : timeline B M d (i+1) = timeline B M d i := by
  rw [timeline,if_pos (by omega),timeline,if_pos hi]

theorem split {i : ℕ} (hi : i < 2*d) :
    (∃ j < d, i = 2*j) ∨ (∃ j < d, i = 2*j+1) := by
  by_cases h : i % 2 = 0
  · exact Or.inl ⟨i/2,by omega,by omega⟩
  exact Or.inr ⟨i/2,by omega,by omega⟩

def width (J T : Type*) [Fintype J] [Fintype T] :=
  max (breadth J) (breadth T)

theorem positive (J T : Type*) [Fintype J] [Fintype T] : 0 < width J T :=
  lt_of_lt_of_le (show 0 < breadth J from Fintype.card_pos) (le_max_left _ _)

theorem widen {P Q : Cells Ω} {a b : ℕ} (h : Lists Q P a) (le : a ≤ b) :
    Lists Q P b := by
  intro x
  obtain ⟨s,small,ok⟩ := h x
  exact ⟨s,small.trans le,ok⟩

theorem alone (P : Cells Ω) {b : ℕ} (pos : 0 < b) : Lists P P b := by
  intro x
  exact ⟨{P.atPoint x},by simpa using pos,fun _ hy => Finset.mem_singleton.mpr (P.stable hy)⟩


end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! The concrete finite-depth tree. Its prediction at every node
uses the unique child of mass greater than one half, when such a
child exists. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


namespace Data
variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {w : ℕ → Ω → ℝ}
variable [Fintype J] [Fintype T] (h : Data W R Y X offset w)
    (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) (d : ℕ)

def record := timeline (h.coarse μ k) (h.half μ k) d

theorem nest (i : ℕ) : (h.record μ k d (i+1)).refines (h.record μ k d i) ∧
    Lists (h.record μ k d (i+1)) (h.record μ k d i) (width J T) := by
  unfold record
  by_cases last : 2*d ≤ i
  · rw [padded _ _ _ last]
    exact ⟨fun _ => Subset.rfl,alone _ (positive J T)⟩
  rcases Weave.split d (lt_of_not_ge last) with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · rw [before _ _ _ hj.le,during _ _ _ hj]
    exact ⟨(h.move μ k j).nest,widen (h.move μ k j).width (le_max_left _ _)⟩
  rw [after _ _ _ hj,during _ _ _ hj]
  exact ⟨(h.fix μ k j).nest,widen (h.fix μ k j).width (le_max_right _ _)⟩

def tree : Tree Ω (width J T) :=
  Tree.byHalf μ (h.record μ k d) (fun i => (h.nest μ k d i).1)
    (positive J T) (fun i => (h.nest μ k d i).2)

theorem honest : (h.tree μ k d).honest μ :=
  Tree.honest_byHalf _ _ _ _ _

theorem word (i : ℕ) : W.refines ((h.tree μ k d).R i) := by
  change W.refines (timeline (h.coarse μ k) (h.half μ k) d i)
  rw [timeline]
  split
  · exact (h.stage μ k d).read
  split
  · exact (h.stage μ k (i/2)).read
  exact (h.move μ k (i/2)).read

theorem even_index (i : ℕ) : (h.tree μ k d).R (2*i) = h.coarse μ k (min i d) :=
  Weave.even (h.coarse μ k) (h.half μ k) d i

theorem root : (h.tree μ k d).R 0 = R := by
  simpa only [mul_zero,Nat.zero_min,h.initial_eq μ k] using h.even_index μ k d 0

theorem final : (h.tree μ k d).R (2*d) = h.coarse μ k d := by
  rw [h.even_index,min_self]

theorem prior {i : ℕ} (hi : i ≤ d) : (h.tree μ k d).R (2*i) = h.coarse μ k i :=
  before (h.coarse μ k) (h.half μ k) d hi

theorem mid {i : ℕ} (hi : i < d) : (h.tree μ k d).R (2*i+1) = h.half μ k i :=
  during (h.coarse μ k) (h.half μ k) d hi

theorem later {i : ℕ} (hi : i < d) : (h.tree μ k d).R (2*i+1+1) = h.coarse μ k (i+1) :=
  after (h.coarse μ k) (h.half μ k) d hi

theorem constancy (i : ℕ) (hi : 2*d ≤ i) :
    (h.tree μ k d).R (i+1) = (h.tree μ k d).R i :=
  padded (h.coarse μ k) (h.half μ k) d hi

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! Finitely many word readings become exactly determined after
some finite depth. No estimate on the last depth, and in particular
no arithmetic separation hypothesis, is used. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


open Filter

variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {w : ℕ → Ω → ℝ}

def exactOn (Y : J → Ω → ℝ) (P : Cells Ω) := ∀ j, P.Known (Y j)

theorem eventually_exact [Fintype J] (h : ∀ j, W.Known (Y j)) :
    ∀ᶠ d : ℕ in atTop, ∀ P, fine Y P (offset+d) → exactOn Y P := by
  let rep (C : ↥W.parts) := (W.represented C.property).choose
  let point (x : Ω) : ↥W.parts := ⟨W.atPoint x,W.finite.mem_toFinset.mpr (mem_range_self _)⟩
  have eq (j : J) (x : Ω) : Y j (rep (point x)) = Y j x := by
    have same : W.atPoint (rep (point x)) = W.atPoint x :=
      (W.represented (point x).property).choose_spec
    exact h j _ _ (same.subset (W.mem _))
  have sep : ∀ᶠ d : ℕ in atTop, ∀ j, ∀ a b : ↥W.parts,
      4^(offset+d) * |Y j (rep a) - Y j (rep b)| ≤ 1 → Y j (rep b) = Y j (rep a) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases same : Y j (rep a) = Y j (rep b)
    · exact Eventually.of_forall fun _ _ => same.symm
    have gap := abs_pos.mpr (sub_ne_zero.mpr same)
    have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const gap
    filter_upwards [t.eventually (eventually_gt_atTop 1)] with d hd
    intro small
    exact (not_le_of_gt hd ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_add_left d offset)) gap.le).trans small)).elim
  filter_upwards [sep] with d hd
  intro P fineP j x y hy
  simpa only [eq] using hd j (point x) (point y) (by
    rw [eq,eq]
    exact fineP x y hy j)

theorem exactOn.fine {P : Cells Ω} (h : exactOn Y P) (i : ℕ) : Mesh.fine Y P i := by
  intro x y hy j
  rw [h j x y hy,sub_self,abs_zero,mul_zero]
  exact zero_le_one


end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! The padded tree reaches every requested precision at even
indices, including requests which extend beyond the last cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


open Filter

namespace Data
variable {Ω J T : Type*} [MeasurableSpace Ω]
    {W R : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
    {offset : ℕ} {w : ℕ → Ω → ℝ}
variable [Fintype J] [Fintype T] (h : Data W R Y X offset w)
    (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) (d : ℕ)

def saturated := exactOn Y (h.coarse μ k d) ∧ exactOn X (h.coarse μ k d)

theorem saturates : ∀ᶠ d : ℕ in atTop, h.saturated μ k d := by
  filter_upwards [eventually_exact (offset := offset) h.moving,
    eventually_exact (offset := offset) h.fixed] with i hy hx
  exact ⟨hy _ (h.stage μ k i).rangeY,hx _ (h.stage μ k i).rangeX⟩

theorem precision (last : h.saturated μ k d) (i : ℕ) :
    fine Y ((h.tree μ k d).R (2*i)) (offset+i) ∧
    fine X ((h.tree μ k d).R (2*i)) (offset+i) := by
  rw [h.even_index]
  rcases le_total i d with le|le
  · rw [min_eq_left le]
    exact ⟨(h.stage μ k i).rangeY,(h.stage μ k i).rangeX⟩
  rw [min_eq_right le]
  exact ⟨last.1.fine _,last.2.fine _⟩

theorem read_root (i : ℕ) : ((h.tree μ k d).R i).refines R := by
  have r := (h.tree μ k d).deeper 0 i
  rwa [zero_add,h.root] at r

theorem resolves (last : h.saturated μ k d) {Q : Cells Ω}
    (decode : ∀ x, ∀ y ∈ R.atPoint x,
      (∀ j, Y j y = Y j x) → (∀ t, X t y = X t x) → y ∈ Q.atPoint x) :
    ((h.tree μ k d).R (2*d)).refines Q := by
  rw [h.final]
  intro x y hy
  exact decode x y ((h.stage μ k d).root x hy) (fun j => last.1 j x y hy)
    (fun t => last.2 t x y hy)

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! Charge the odd (fixed) steps and the inactive even steps to the
fixed budget. The inactive terms vanish exactly, including all
splits that distinguish only null words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


open Levels
variable {A : Type*} [MeasurableSpace A] (μ : Measure (Path A)) [IsFiniteMeasure μ]
    (W : Cells (Path A)) {b : ℕ} (t : Tree (Path A) b) (d : ℕ)

def selected := (Finset.range (2*d)).filter fun i =>
  (∃ j < d, i = 2*j) ∧ ∃ D ∈ (t.R i).parts, active μ W (t.R (i+1)) D

def oddSteps := (Finset.range d).image fun j => 2*j+1

omit [IsFiniteMeasure μ] in
theorem selected_sub : selected μ W t d ⊆ Finset.range (2*d) := Finset.filter_subset _ _

omit [IsFiniteMeasure μ] in
theorem selected_spec {i : ℕ} (hi : i ∈ selected μ W t d) :
    (∃ j < d, i = 2*j) ∧ ∃ D ∈ (t.R i).parts, active μ W (t.R (i+1)) D :=
  (Finset.mem_filter.mp hi).2

def index (offset i : ℕ) := offset + i/2

omit [IsFiniteMeasure μ] in
theorem unique (offset : ℕ) : Set.InjOn (index offset) (selected μ W t d) := by
  intro i hi j hj eq
  obtain ⟨a,_,ea⟩ := (selected_spec μ W t d hi).1
  obtain ⟨b,_,eb⟩ := (selected_spec μ W t d hj).1
  unfold index at eq
  omega

omit [IsFiniteMeasure μ] in
theorem odd_sub : oddSteps d ⊆ Finset.range (2*d) \ selected μ W t d := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have h := Finset.mem_range.mp hj
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
  intro bad
  obtain ⟨a,_,ea⟩ := (selected_spec μ W t d bad).1
  omega

theorem odd_cost :
    t.costAt μ (Finset.range (2*d) \ selected μ W t d) =
      ∑ j ∈ Finset.range d, entropy μ univ (t.R (2*j+1+1)) (t.R (2*j+1)) := by
  let f := fun i => entropy μ univ (t.R (i+1)) (t.R i)
  have no (i) (hi : i ∈ Finset.range (2*d) \ selected μ W t d) (out : i ∉ oddSteps d) :
      f i = 0 := by
    obtain ⟨cap,missing⟩ := Finset.mem_sdiff.mp hi
    rcases Weave.split d (Finset.mem_range.mp cap) with even|⟨j,hj,rfl⟩
    · apply inactive μ (W := W) (t.nest i)
      exact fun D hd activeD => missing (Finset.mem_filter.mpr ⟨cap,even,D,hd,activeD⟩)
    exact (out (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)).elim
  refine (Finset.sum_subset (f := f) (odd_sub μ W t d) no).symm.trans ?_
  rw [oddSteps,Finset.sum_image]
  intro i _ j _ eq
  dsimp only at eq
  omega


end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! Both tree costs are controlled by the same finite sum of
integrals. The remaining dictionary term has a logarithmic
dependence on the number of independent copies. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


def budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : ℕ → Ω → ℝ) (d : ℕ) :=
  ∑ i ∈ Finset.range d, ∫ z, w i z ∂μ

open Levels
namespace Data
variable {A J T : Type*} [MeasurableSpace A]
    {W R : Cells (Path A)} {Y : J → Path A → ℝ} {X : T → Path A → ℝ}
    {offset : ℕ} {w : ℕ → Path A → ℝ}
    [Fintype J] [Fintype T] (h : Data W R Y X offset w)
    (μ : Measure (Path A)) [IsFiniteMeasure μ] (k d : ℕ)
local notation "𝓣" => h.tree μ k d
local notation "𝓘" => selected μ W 𝓣 d

theorem fixed_cost {I : Type*} [Fintype I] (code : Copies.coded R X I) :
    k * (𝓣).costAt μ (Finset.range (2*d) \ 𝓘) ≤
      μ.real univ * ((Fintype.card I:ℝ) * (Real.log (k+1) / Real.log 2)) +
        Fixed.coefficient T k * budget μ w d := by
  rw [odd_cost]
  refine le_of_eq_of_le ?_ (h.cost μ k code d)
  apply congrArg ((k:ℝ) * ·)
  exact Finset.sum_congr rfl fun i hi => by
    rw [h.later μ k d (Finset.mem_range.mp hi),h.mid μ k d (Finset.mem_range.mp hi)]

theorem positive_price {i : ℕ} (hi : i ∈ 𝓘) :
    (∀ p, 0 ≤ h.price μ k i p) ∧ Integrable (h.price μ k i) (μ.prod μ) := by
  obtain ⟨a,_,rfl⟩ := (selected_spec μ W 𝓣 d hi).1
  exact ⟨(h.move μ k a).nonnegative,(h.move μ k a).integrable⟩

theorem moving_cost :
    (𝓣).price μ 𝓘 (h.price μ k) ≤ 256 * Fintype.card J * budget μ w d := by
  let S := (Finset.range d).image (fun j => 2*j)
  have sub : 𝓘 ⊆ S := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := (selected_spec μ W 𝓣 d hi).1
    exact Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,rfl⟩
  let f := fun i => ∑ D ∈ ((𝓣).R i).parts, pairPrice μ (h.price μ k i) D
  have ok (i) (hi : i ∈ S) : 0 ≤ f i := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.sum_nonneg fun _ _ => pairPrice_nn μ (h.move μ k a).nonnegative _
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun i hi _ => ok i hi)).trans ?_
  have inj : Set.InjOn (fun j : ℕ => 2*j) (Finset.range d) := by
    intro i _ j _ eq
    dsimp only at eq
    omega
  unfold S
  rw [Finset.sum_image inj,budget,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  unfold f
  rw [h.prior μ k d (Finset.mem_range.mp hi).le]
  exact (h.move μ k i).total

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! The adaptive tree satisfies all selection, mass and charging
requirements of the polynomial level bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


open Levels Transfer
namespace Data
variable {A K U T : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype K] [Fintype U] [Fintype T]
    {s : A → RatioMark K} {c : A → Space K} {E : Space K →ₗ[ℝ] (U → ℝ)}
    {R : Cells (Path A)} {X : T → Path A → ℝ} {n offset : ℕ} {w : ℕ → Path A → ℝ}
    (h : Data (words A n) R (Mesh.readings s c E n) X offset w)
    (μ : Measure (Path A)) [IsFiniteMeasure μ] (k d : ℕ)
local notation "𝓣" => h.tree μ k d
local notation "𝓘" => selected μ (words A n) 𝓣 d

theorem separates {i : ℕ} (hi : i ∈ 𝓘) (D : Set (Path A))
    (hd : D ∈ ((𝓣).R i).parts) :
    splits s c E n (index offset i) ((𝓣).R (i+1)) D (h.price μ k i) := by
  obtain ⟨a,ha,rfl⟩ := (selected_spec μ (words A n) 𝓣 d hi).1
  rw [h.prior μ k d ha.le] at hd
  rw [h.mid μ k d ha,index,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact split_price s c E μ (h.move μ k a) (h.stage μ k a).rangeY hd

theorem setup {C : ℕ} (small : μ.real univ ≤ 1)
    (mass : floorMass μ (words A n) (C*(n+1)))
    (cap : 256 * Fintype.card (U × Option K) * budget μ w d ≤ 2^(C*(n+1))) :
    Setup μ 𝓣 s c E (words A n) n C (2*d) 𝓘 (index offset) (h.price μ k) := by
  refine ⟨small,mass,selected_sub _ _ _ _,unique _ _ _ _ _,h.word μ k d,
    h.honest μ k d,h.constancy μ k d,?_,?_,(h.moving_cost μ k d).trans cap,?_,?_⟩
  · exact fun _ hi => (h.positive_price μ k d hi).1
  · exact fun _ hi => (h.positive_price μ k d hi).2
  · exact fun _ hi => (selected_spec μ (words A n) 𝓣 d hi).2
  exact fun _ hi => h.separates μ k d hi

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! The remaining packet condition mentions only local sets of
words, their geometry and the common observation. It does not
depend on any entropy, adaptive shift or selected tree. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


def close {Ω J T : Type*} (Y : J → Ω → ℝ) (X : T → Ω → ℝ) (j : ℕ) (x y : Ω) :=
  (∀ a, 4^j * |Y a x - Y a y| ≤ 1) ∧ (∀ b, 4^j * |X b x - X b y| ≤ 1)

def cluster {Ω J T : Type*} [MeasurableSpace Ω] (R : Cells Ω)
    (Y : J → Ω → ℝ) (X : T → Ω → ℝ) (j : ℕ) (D : Set Ω) :=
  ∀ x ∈ D, ∀ y ∈ D, y ∈ R.atPoint x ∧ close Y X j x y

open Levels Transfer
namespace Data
variable {A K U T : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype K] [Fintype U] [Fintype T]
    {s : A → RatioMark K} {c : A → Space K} {E : Space K →ₗ[ℝ] (U → ℝ)}
    {R : Cells (Path A)} {X : T → Path A → ℝ} {n offset : ℕ} {w : ℕ → Path A → ℝ}
    (h : Data (words A n) R (Mesh.readings s c E n) X offset w)
    (μ : Measure (Path A)) [IsFiniteMeasure μ] (k d : ℕ)
local notation "𝓣" => h.tree μ k d
local notation "𝓘" => selected μ (words A n) 𝓣 d

variable {O : Cells (Path A)} {C M : ℕ} {κ r : ℝ}

def localTests (O R : Cells (Path A)) (s : A → RatioMark K)
    (c : A → Space K) (E : Space K →ₗ[ℝ] (U → ℝ)) (X : T → Path A → ℝ)
    (n offset C M : ℕ) (κ r : ℝ) :=
  ∀ j ≥ offset, ∀ L : ℕ, Even L → M * r < L → L ≤ Levels.window (Levels.order A K U C) M n →
    ∀ D : Set (Path A), cluster R (Mesh.readings s c E n) X j D → 0 < μ.real D →
      packets μ (words A n) O D (κ * L)
        (fun x y => y ∈ D ∧ close (Mesh.readings s c E n) X (j+L/2) x y)
        (far s c E n j (κ * L))

theorem packet_tests (last : h.saturated μ k d)
    (test : localTests μ O R s c E X n offset C M κ r) :
    tests μ 𝓣 s c E (words A n) O n C M κ r 𝓘 (index offset) := by
  intro i hi L evenL low cap D hd positive
  obtain ⟨j,_,rfl⟩ := (selected_spec μ (words A n) 𝓣 d hi).1
  have ix : index offset (2*j) = offset+j := by unfold index; omega
  rw [ix]
  have small : cluster R (Mesh.readings s c E n) X (offset+j) D := by
    intro x hx y hy
    have mem : y ∈ ((𝓣).R (2*j)).atPoint x := by rw [((𝓣).R (2*j)).eq_of_mem hd hx]; exact hy
    obtain ⟨y1,y2⟩ := h.precision μ k d last j
    exact ⟨h.read_root μ k d _ _ mem,y1 x y mem,y2 x y mem⟩
  refine ⟨_,?_,test (offset+j) (Nat.le_add_right _ _) L evenL low cap D small positive⟩
  intro x hx y hy
  have prev := (𝓣).deeper (2*j) L x hy
  rw [((𝓣).R (2*j)).eq_of_mem hd hx] at prev
  refine ⟨prev,?_⟩
  have eq : 2*j+L = 2*(j+L/2) := by obtain ⟨_,e⟩ := evenL; omega
  rw [eq] at hy
  rw [add_assoc]
  obtain ⟨y1,y2⟩ := h.precision μ k d last (j+L/2)
  exact ⟨y1 x y hy,y2 x y hy⟩

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! Explicit cost after eliminating the tree and its selected
levels. For each fixed preliminary block length one can first make
the dictionary contribution small by increasing k. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
open Rare Mesh
namespace Weave


def dictionary (k : ℕ) := Real.log (k+1) / Real.log 2

theorem dictionary_nn (k : ℕ) : 0 ≤ dictionary k :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) log_two_pos.le

def priceFactor (J : Type*) [Fintype J] := 256 * (Fintype.card J:ℝ)

def fixedPart (T : Type*) [Fintype T] (k : ℕ) (N Z : ℝ) :=
  (N * dictionary k + Fixed.coefficient T k * Z) / k

def bill (J T : Type*) [Fintype J] [Fintype T] (k M : ℕ) (κ r N Z : ℝ) :=
  let b := width J T
  (1 + Tree.weight b M κ r) * fixedPart T k N Z +
    (2 * Tree.weight b M κ r + (Real.log 2)⁻¹ * b) * (priceFactor J * Z) +
    b * (2 / Real.log 2)

open Levels
namespace Data
variable {A J T : Type*} [MeasurableSpace A]
    {W R : Cells (Path A)} {Y : J → Path A → ℝ} {X : T → Path A → ℝ}
    {offset : ℕ} {w : ℕ → Path A → ℝ}
    [Fintype J] [Fintype T] (h : Data W R Y X offset w)
    (μ : Measure (Path A)) [IsFiniteMeasure μ] (k d : ℕ)
local notation "𝓣" => h.tree μ k d
local notation "𝓘" => selected μ W 𝓣 d

variable {Z : ℝ}

theorem fixed_bound {I : Type*} [Fintype I] (code : Copies.coded R X I)
    (pos : 0 < k) (small : μ.real univ ≤ 1) (cap : budget μ w d ≤ Z) :
    (𝓣).costAt μ (Finset.range (2*d) \ 𝓘) ≤ fixedPart T k (Fintype.card I) Z := by
  rw [fixedPart,le_div_iff₀ (by exact_mod_cast pos : (0:ℝ) < k),mul_comm]
  refine (h.fixed_cost μ k d code).trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg _) (dictionary_nn k)) small
  exact mul_le_mul_of_nonneg_left cap (by unfold Fixed.coefficient Fixed.factorK; positivity)

theorem moving_bound (cap : budget μ w d ≤ Z) :
    (𝓣).price μ 𝓘 (h.price μ k) ≤ priceFactor J * Z :=
  (h.moving_cost μ k d).trans (mul_le_mul_of_nonneg_left cap (by positivity))

theorem bill_bound {I : Type*} [Fintype I] (code : Copies.coded R X I)
    (pos : 0 < k) (small : μ.real univ ≤ 1) (cap : budget μ w d ≤ Z)
    {M : ℕ} {κ r : ℝ} (hm : 0 < M) (hp : 0 < κ) (hr : 0 ≤ r) :
    let b := width J T
    (1 + Tree.weight b M κ r) * (𝓣).costAt μ (Finset.range (2*d) \ 𝓘) +
      (2 * Tree.weight b M κ r + (Real.log 2)⁻¹ * b) * (𝓣).price μ 𝓘 (h.price μ k) +
      b * (2 / Real.log 2) ≤ bill J T k M κ r (Fintype.card I) Z := by
  have weight := Tree.weight_nn (width J T) hm hp hr
  have log := log_two_pos
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h.fixed_bound μ k d code pos small cap) (by positivity))
    (mul_le_mul_of_nonneg_left (h.moving_bound μ k d cap) (by positivity))) le_rfl

end Data

end Weave
end CutOverlaps.Dictionary.MetricCode
end

/-! A trial using only an initial code, an annular weight budget
and the local packet tests. No choice of grids, depth, tuple laws
or test subtrees is assumed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


open Levels Rare

namespace Weave

theorem trial {V : Plane K} {g : ℕ → ℕ} {D : ℝ} {n : ℕ}
    {keep μ : Measure (Path A)} [IsFiniteMeasure keep] [IsFiniteMeasure μ]
    (sub : keep ≤ p.law) (cover : covers (words A n) keep μ)
    (density : Dominates p.law μ D)
    {O : Cells (Path A)} (capture : ∃ R, (((sourcePoint r (normalized norm V)).read R).pair
      (gap A n (g n))).refines O)
    {C M k offset : ℕ} {κ low Z : ℝ}
    {J U T I : Type*} [Fintype J] [Fintype U] [Fintype T] [Fintype I]
    {a : A → RatioMark J} {v : A → Space J} {E : Space J →ₗ[ℝ] (U → ℝ)}
    {R : Cells (Path A)} {X : T → Path A → ℝ} {w : ℕ → Path A → ℝ}
    (h : Data (words A n) R (Mesh.readings a v E n) X offset w)
    (code : Copies.coded R X I) (hk : 0 < k)
    (small : μ.real univ ≤ 1) (mass : floorMass μ (words A n) (C*(n+1)))
    (cap : priceFactor (U × Option J) * Z ≤ 2^(C*(n+1)))
    (coverCost : ∀ d, budget μ w d ≤ Z)
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low)
    (test : Data.localTests μ O R a v E X n offset C M κ low)
    (fine : R.refines (Natural.word s (offsets c V) n))
    (decode : ∀ x, ∀ y ∈ R.atPoint x,
      (∀ j, Mesh.readings a v E n j y = Mesh.readings a v E n j x) →
      (∀ t, X t y = X t x) → y ∈ (productLabel (induced s c V) n).atPoint x) :
    ∃ q : Trial r norm p V g D (1/32) n,
      q.initialCost = entropy μ univ R (Natural.word s (offsets c V) n) ∧
      q.rejected ≤ 1/32 * bill (U × Option J) T k M κ low (Fintype.card I) Z ∧
      q.lost = (p.law - keep).real univ * (Real.log (Fintype.card A) / Real.log 2) := by
  obtain ⟨d,last⟩ := (h.saturates μ k).exists
  have fees : 256 * Fintype.card (U × Option J) * budget μ w d ≤ 2^(C*(n+1)) :=
    (mul_le_mul_of_nonneg_left (coverCost d) (by positivity)).trans cap
  have setup := h.setup μ k d small mass fees
  have tests := h.packet_tests μ k d last test
  have solved := h.resolves μ k d last (Q := productLabel (induced s c V) n) decode
  have root : ((h.tree μ k d).R 0).refines (Natural.word s (offsets c V) n) := by
    rw [h.root]
    exact fine
  obtain ⟨q,initial,rejected,lost⟩ := geometric_trial r norm p sub cover density capture
    setup pos hm even many hr tests root solved
  rw [h.root] at initial
  refine ⟨q,initial,rejected.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)),lost⟩
  exact h.bill_bound μ k d code hk small (coverCost d) hm pos (by linarith only [hr])


end Weave
end CutOverlaps.Dictionary.MetricCode
end
