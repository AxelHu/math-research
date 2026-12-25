import CutOverlaps.EntropyProfile
import CutOverlaps.LocalLists
import CutOverlaps.PastPull
import CutOverlaps.PastTails
import CutOverlaps.QuotientDepths
import CutOverlaps.QuotientFinal
import CutOverlaps.RotationAffineTests
import CutOverlaps.SpatialCells

/-! The upper profile in an arbitrary finite directional atlas.
Every interval of dyadic scales has a bound independent of its starting depth. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem window_profile {T : Finset (Axis K)} (h : detects T) :
    Angles.UniformProfile p (readings r norm T) (dim r norm p) := by
  let d := metric_data r norm p h
  let Q := view r norm h
  intro t gt
  have pos := positive_clock p r
  obtain ⟨a,ε,ha,below,small,pay⟩ := ProfileArithmetic.choose_loss pos
    (show dim r norm p * Natural.chi p s / Natural.chi p s < t by
      rwa [mul_div_cancel_right₀ _ pos.ne']) (Fintype.card ↥T)
  have lim := source_slope r norm p
  have bound := lim.eventually_lt_const (lt_add_of_pos_right _ small)
  have rare := (late_rare p r below).eventually_lt_const small
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((bound.and rare).and (eventually_gt_atTop 0))
  have nn := add_nonneg (mul_nonneg (MetricCode.nn r norm p) pos.le) small.le
  let C := bits (1/(2*d.M))+1
  filter_upwards [ProfileArithmetic.choose_prefix ha nn pay C (Presentation.listCost ↥T) N] with L levels
  intro u
  obtain ⟨n,hn,ready,high⟩ := levels
  obtain ⟨⟨entry,cheap⟩,live⟩ := hN n hn
  have q : (sourcePoint r norm).pointInfo p n ≤ (dim r norm p * Natural.chi p s+ε)*n :=
    ((div_lt_iff₀ (Nat.cast_pos.mpr live)).mp entry).le
  let B := (late s n (depthAt a n))ᶜ
  have price : p.law.real Bᶜ ≤ ε := by
    rw [show Bᶜ = late s n (depthAt a n) from compl_compl _]
    exact cheap.le
  have fast : ∀ x ∈ B, Q.fast n L x := by
    intro x hx
    have le : depthAt a n ≤ Natural.L s n x := le_of_not_gt hx
    apply d.fast
    have z : (Natural.L s n x:ℝ) ≤ bits (multiply s n x).ratio :=
      Nat.floor_le (bits_nonneg (multiply s n x).pos.le (multiply s n x).small)
    have floor : a*n < (depthAt a n:ℝ)+1 := Nat.lt_floor_add_one _
    change (L:ℝ) + bits (1/(2*d.M)) ≤ bits (multiply s n x).ratio
    unfold C at ready
    linarith only [z,Nat.cast_le (α:=ℝ) |>.mpr le, floor, ready]
  exact (Q.profile_cost p (point_measurable r norm) (late_meas s n _).compl fast u).trans
    ((add_le_add q (add_le_add le_rfl (mul_le_mul_of_nonneg_right price (by positivity)))).trans high)

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Translations cost a constant at each endpoint, uniformly in the shift.
The selected coarse grid may therefore be chosen to avoid boundaries. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows

section
variable {A I : Type*} [MeasurableSpace A] [Fintype I] (p : Process A) (g : Coding A I)

theorem move (u : ℕ) (θ τ : ℝ) :
    entropyOf p (g.cell θ u) ≤ entropyOf p (g.cell τ u) + bits (1/(Phase.count I:ℝ)) := by
  have precision : g.precision (g.cell τ u) 0 (period u) := by
    intro x y same
    rw [Coding.shift_zero,Coding.shift_zero]
    exact Coding.within_of_cell same
  have price := (g.lists θ precision).price p.law (count_pos I) MeasurableSet.univ
  rw [Coding.moved_zero,probReal_univ,one_mul] at price
  exact (le_add_of_nonneg_right (entropy_nonneg p.law MeasurableSet.univ
    (g.cell τ u) (g.cell θ u))).trans ((swap_cost p _ _).le.trans (add_le_add le_rfl price))

theorem nested_cost (u k : ℕ) (θ : ℝ) :
    entropy p.law univ (g.cell θ (u+k)) (g.cell θ u) =
      entropyOf p (g.cell θ (u+k)) - entropyOf p (g.cell θ u) := by
  apply Angles.difference
  intro x y same
  exact g.cell_iff.mpr fun i => nested (Nat.le_add_right _ _) (g.cell_iff.mp same i)

theorem translated {D : ℝ} (h : Angles.UniformProfile p g D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (u : ℕ) (θ : ℝ),
      entropy p.law univ (g.cell θ (u+k)) (g.cell θ u) ≤ (D+ε)*k := by
  have pos := half_pos he
  obtain ⟨n,_,pay⟩ := Frames.Pace.stretch (2*bits (1/(Phase.count I:ℝ))) pos
  filter_upwards [h _ (lt_add_of_pos_right D pos),eventually_ge_atTop n] with k hk hn u θ
  have small := pay.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) pos.le)
  rw [nested_cost]
  linarith only [hk u,small,move p g u 0 θ,move p g (u+k) θ 0]
end

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem upper {T : Finset (Axis K)} (h : detects T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (u : ℕ) (θ : ℝ),
      entropy p.law univ ((readings r norm T).cell θ (u+k)) ((readings r norm T).cell θ u) ≤
        (dim r norm p+ε)*k :=
  translated p _ (window_profile r norm p h) he

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! A single error variable for all past words and all directions.
No conditional independence or mixing rate for the source is imposed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def slope (D δ : ℝ) (u : Mode K) := if u.val = 0 then D else D-1+2*δ

theorem profile_of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p)) :
    ∃ δ : ℝ, 0 < δ ∧ Past.profile p r norm (dim r norm p) δ := by
  have exactD := (dim_spec r norm p).pointwise
  obtain ⟨w,dw,hw⟩ : ∃ w : ℝ, dim r norm p-1 < w ∧ projectedTail p r norm w := by
    by_cases hd : 1 ≤ dim r norm p
    · exact image_projected p r norm hp hd exactD (gap hd)
    exact ⟨0,sub_neg.mpr (not_le.mp hd),projectedTail.of_nonpositive p r norm le_rfl⟩
  let δ := (w-(dim r norm p-1))/2
  have pos : 0 < δ := half_pos (sub_pos.mpr dw)
  exact ⟨δ,pos,lowerTail.profile p r norm (MetricCode.nn r norm p) pos.le
    (projectedTail.lowerTail p r norm exactD (by unfold δ; linarith only) hw)⟩

omit [Nonempty A] [Fintype K] in
theorem old_word (n : ℕ) (x : Path A) :
    MeasurableSet[Past.complete (fun _ : Path A => fun _ : K => (0 : Fin 7))]
      ((Grid.past A n).atPoint x) := by
  let readOld (z : ((i : ℕ) → Word A i) × (K → Fin 7)) := z.1 n
  have mr : Measurable readOld := (measurable_pi_apply n).comp measurable_fst
  exact ⟨readOld ⁻¹' {block 0 n (MobiusOverlaps.Cuts.shift (-(n:ℤ)) x)},
    mr (measurableSet_singleton _),rfl⟩

def Start (D δ : ℝ) (k : ℕ) (e : Path A → ℝ) :=
  ∀ (n : ℕ) (x : Path A) (u : Mode K),
    let H := (Grid.past A n).atPoint x
    p.law.real H * (slope D δ u * k) ≤
      entropy p.law H (actualGrid r norm k u) (blank _) + ∫ y in H, e y ∂p.law

theorem starts {D δ : ℝ} (full : Past.profile p r norm D δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ e : Path A → ℝ, Integrable e p.law ∧
      (∀ᵐ x ∂p.law, 0 ≤ e x) ∧ (∫ x, e x ∂p.law) ≤ ε*k ∧ Start r norm p D δ k e := by
  let L := fun _ : Path A => fun _ : K => (0 : Fin 7)
  have mL : Measurable L := measurable_const
  filter_upwards [full ε he] with k ready
  obtain ⟨e,it,nn,avg,all⟩ := ready L mL
  refine ⟨e,it,nn,avg,fun n x u => ?_⟩
  have a := local_test p.law (complete_sub mL) (actualGrid r norm k u)
    (old_word (K:=K) n x) it (all u)
  dsimp only
  rw [normalized_entropy p.law ((Grid.past A n).meas x)]
  change p.law.real ((Grid.past A n).atPoint x) * (D*k+2*δ*k) ≤ _ at a
  unfold slope
  unfold bonus at a
  split_ifs at a ⊢ <;> linarith only [a]

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! First forward crossings form a finite partition by complete cylinders.
The reverse multiplicity is bounded even when a word goes through
several adjacent test windows. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
    {x y : Path A} {n m : ℕ} {u : ℝ}

def cross (s : A → RatioMark K) (u : ℝ) (n : ℕ) :=
  {x : Path A | u ≤ front s x n ∧ ∀ j < n, front s x j < u}

theorem cross_eq (a : x ∈ cross s u n) (b : x ∈ cross s u m) : n = m := by
  rcases lt_trichotomy n m with lt | eq | gt
  · exact (not_lt.mpr a.1 (b.2 n lt)).elim
  · exact eq
  exact (not_lt.mpr b.1 (a.2 m gt)).elim

include r in
theorem cross_band (hu : 0 ≤ u) (a : x ∈ cross s u n) : front s x n ∈ Icc u (u+r.hi) := by
  refine ⟨a.1,?_⟩
  cases n with
  | zero => simpa [front,Lags.time] using add_nonneg hu (r.positive.le.trans r.ordered)
  | succ n =>
    have up := (front_bound r x (Nat.le_succ n)).2
    push_cast at up
    linarith only [a.2 n (Nat.lt_succ_self n),up]

include r in
theorem cross_all (hu : 0 ≤ u) (x : Path A) : ∃ n ∈ sizes r u, x ∈ cross s u n := by
  obtain ⟨j,gap⟩ := reaches r x hu
  have h : ∃ n, u ≤ front s x n := ⟨j,gap.1⟩
  have a : x ∈ cross s u (Nat.find h) :=
    ⟨Nat.find_spec h,fun i hi => lt_of_not_ge (Nat.find_min h hi)⟩
  refine ⟨_,band_size (n:=0) (x:=x) r ?_,a⟩
  simpa only [band,mem_setOf_eq,Coding.shift_zero] using cross_band r hu a

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem word_time (same : y ∈ (words A n).atPoint x) {j : ℕ} (hj : j ≤ n) :
    front s y j = front s x j := by
  change block 0 n y = block 0 n x at same
  refine front_same fun i hi => ?_
  simpa [MobiusOverlaps.Cuts.block] using congrFun same (⟨i,hi.trans_le hj⟩ : Fin n)

theorem cross_stable (hx : x ∈ cross s u n) (hy : y ∈ (words A n).atPoint x) :
    y ∈ cross s u n :=
  ⟨by rw [word_time hy le_rfl]; exact hx.1,
    fun j hj => by rw [word_time hy hj.le]; exact hx.2 j hj⟩

theorem cross_meas (s : A → RatioMark K) (u : ℝ) (n : ℕ) :
    MeasurableSet (cross s u n) :=
  Angles.cells_measurable (words A n) fun _ hx _ hy => cross_stable hx hy

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem cross_cover (hu : 0 ≤ u) : (⋃ n ∈ sizes r u, cross s u n) = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    obtain ⟨i,hi,h⟩ := cross_all r hu x
    exact Set.mem_iUnion₂.mpr ⟨i,hi,h⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem backward (hu : 0 ≤ u) :
    Reverse.overlap (sizes r u) (fun n => MobiusOverlaps.Cuts.shift (-(n:ℤ)) ⁻¹' cross s u n)
      (multiplicity r) :=
  Reverse.overlap.count (u:=u) (h:=r.hi) r.positive (rear s)
    (fun z _ _ e => (rear_bound r z e).1)
    (fun _ _ _ h => cross_band r hu h)

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Stationarity of integrals and unnormalized entropy on a restricted
event, including events of mass zero. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A : Type*} [MeasurableSpace A] (p : Process A) {B : Set (Path A)}
    {e : Path A → ℝ}

theorem shift_set (z : ℤ) (mb : MeasurableSet B) (it : Integrable e p.law) :
    (∫ x in shift z ⁻¹' B, e (shift z x) ∂p.law) = ∫ x in B, e x ∂p.law := by
  rw [← integral_indicator (mb.preimage (measurable_shift z)),← integral_indicator mb,
    ← mean_preserved (shift_preserving p z) (it.indicator mb)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [Set.indicator])

theorem shifted_score (n : ℕ) (mb : MeasurableSet B) (X Y : Cells (Path A)) (x : Path A) :
    score p.law (shift n ⁻¹' B) (Grid.moved X n) (Grid.moved Y n) x =
      score p.law B X Y (shift n x) := by
  have a (W : Cells (Path A)) :
      pointCost p.law (shift n ⁻¹' B) (Grid.moved W n) x =
        pointCost p.law B W (shift n x) :=
    congrArg bits (p.shift_measure (mb.inter (W.meas (shift n x))) (n:ℤ))
  exact congrArg₂ (· - ·) (a (Y.pair X)) (a Y)

theorem shifted_entropy (n : ℕ) (mb : MeasurableSet B) (X Y : Cells (Path A)) :
    entropy p.law (shift n ⁻¹' B) (Grid.moved X n) (Grid.moved Y n) =
      entropy p.law B X Y := by
  simp only [entropy,shifted_score p n mb]
  exact shift_set p _ mb (score_integrable p.law _ _ _)

theorem moved_blank (n : ℕ) : Grid.moved (blank (Path A)) n = blank _ := by
  apply Cells.ext
  intro x
  simp [Grid.moved,Cells.pull]

theorem shift_back (z : ℤ) (mb : MeasurableSet B) (it : Integrable e p.law) :
    (∫ x in B, e (shift z x) ∂p.law) = ∫ x in shift (-z) ⁻¹' B, e x ∂p.law := by
  rw [← shift_set p z (mb.preimage (measurable_shift (-z))) it,← Set.preimage_comp,
    ← shift_add,add_neg_cancel,MobiusOverlaps.Cuts.shift_zero,Set.preimage_id]

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Averaging errors after a variable prefix requires only stationarity.
Bounded reverse multiplicity replaces any assertion of independence. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows

theorem overlap_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {I : Finset ℕ} {E : ℕ → Set Ω} {B : ℝ} {f : Ω → ℝ}
    (cover : Reverse.overlap I E B) (m : ∀ i ∈ I, MeasurableSet (E i))
    (it : Integrable f μ) (nn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∑ i ∈ I, (∫ x in E i, f x ∂μ) ≤ B * ∫ x, f x ∂μ := by
  have ok (i) (hi : i ∈ I) := it.indicator (m i hi)
  have a := integral_mono_ae (integrable_finset_sum I ok) (it.const_mul B)
    (show ∀ᵐ x ∂μ, ∑ i ∈ I, (E i).indicator f x ≤ B * f x by
      filter_upwards [nn] with x h
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (cover x) h)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hit : x ∈ E i <;> simp [bit,Set.indicator,hit])
  rw [integral_finset_sum _ ok,integral_const_mul] at a
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ hi => (integral_indicator (m _ hi)).symm)) a

open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
    {x y : Path A} {n m : ℕ} {u : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (p : Process A)
    {e : Path A → ℝ}

def residual (u : ℝ) (e : Path A → ℝ) (x : Path A) :=
  ∑ i ∈ sizes r u, (cross s u i).indicator (fun y => e (shift i y)) x

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem residual_on (hu : 0 ≤ u) (hx : x ∈ cross s u n) :
    residual r u e x = e (shift n x) := by
  obtain ⟨i,hi,ha⟩ := cross_all r hu x
  have hn := cross_eq hx ha
  subst i
  rw [residual,Finset.sum_eq_single_of_mem n hi,Set.indicator_of_mem hx]
  exact fun j _ ne => Set.indicator_of_notMem (fun hj => ne (cross_eq hj hx)) _

theorem residual_cost (hu : 0 ≤ u) (it : Integrable e p.law) (nn : ∀ᵐ x ∂p.law, 0 ≤ e x) :
    Integrable (residual r u e) p.law ∧ (∀ᵐ x ∂p.law, 0 ≤ residual r u e x) ∧
    (∫ x, residual r u e x ∂p.law) ≤ multiplicity r * ∫ x, e x ∂p.law := by
  have ok (i) (_ : i ∈ sizes r u) :
      Integrable ((cross s u i).indicator (fun y => e (shift i y))) p.law :=
    ((shift_preserving p i).integrable_comp_of_integrable it).indicator (cross_meas _ _ _)
  refine ⟨integrable_finset_sum _ ok,?_,?_⟩
  · have good : ∀ᵐ x ∂p.law, ∀ n : ℕ, 0 ≤ e (shift n x) :=
      ae_all_iff.mpr fun n => (shift_preserving p n).quasiMeasurePreserving.ae nn
    filter_upwards [good] with x hx
    obtain ⟨i,_,hi⟩ := cross_all r hu x
    rw [residual_on r hu hi]
    exact hx i
  unfold residual
  rw [integral_finset_sum _ ok]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (overlap_error p.law
    (backward r hu) (fun i _ => (cross_meas s u i).preimage (measurable_shift _)) it nn)
  intro i _
  rw [integral_indicator (cross_meas s u i)]
  exact shift_back p i (cross_meas _ _ _) it

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Two descriptions of the history through a fixed prefix.
Restriction commutes with recentering at its right endpoint. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {x y : Path A} {n m : ℕ}

theorem history_word (h : y ∈ (Grid.history A m n).atPoint x) :
    y ∈ (words A n).atPoint x := by
  change block 0 n y = block 0 n x
  funext i
  exact Grid.mem_history.mp h ((0:ℤ)+i.val) (by omega) (by omega)

theorem history_past (h : y ∈ (Grid.history A m n).atPoint x) :
    y ∈ (Grid.past A m).atPoint x :=
  Grid.mem_history.mpr fun i lo hi => Grid.mem_history.mp h i lo (by omega)

theorem history_eq (m n : ℕ) (x : Path A) :
    (Grid.history A m n).atPoint x = (Grid.past A m).atPoint x ∩ (words A n).atPoint x := by
  ext y
  refine ⟨fun h => ⟨history_past h,history_word h⟩,fun ⟨past,word⟩ => ?_⟩
  change block 0 n y = block 0 n x at word
  refine Grid.mem_history.mpr fun i lo hi => ?_
  rcases lt_or_ge i 0 with neg|pos
  · exact Grid.mem_history.mp past i lo (by omega)
  simpa [MobiusOverlaps.Cuts.block,Int.toNat_of_nonneg pos] using
    congrFun word (⟨i.toNat,by omega⟩ : Fin n)

theorem history_shift (m n : ℕ) (x : Path A) :
    (Grid.history A m n).atPoint x =
      shift n ⁻¹' (Grid.past A (m+n)).atPoint (shift n x) := by
  rw [Grid.history_time]
  rfl

section
variable {K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
    [Nonempty A] {D δ : ℝ} {k : ℕ} {e : Path A → ℝ}

theorem start_at (it : Integrable e p.law) (start : Start r norm p D δ k e)
    (m n : ℕ) (x : Path A) (u : Mode K) :
    let H := (Grid.history A m n).atPoint x
    p.law.real H * (slope D δ u * k) ≤
      entropy p.law H (Grid.moved (actualGrid r norm k u) n) (blank _) +
        ∫ y in H, e (shift n y) ∂p.law := by
  dsimp only
  have h := (Grid.past A (m+n)).meas (shift n x)
  rw [history_shift,p.shift_measure h,← moved_blank n,shifted_entropy p n h,shift_set p _ h it]
  exact start _ _ u

end

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Integration against the tree of first crossings, with a fixed
finite past retained throughout. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
open Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
    {x y : Path A} {n m : ℕ} {u : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (p : Process A)
    {e : Path A → ℝ}

theorem cross_integral (hu : 0 ≤ u) {D : Set (Path A)} (md : MeasurableSet D)
    (it : Integrable e p.law) :
    (∫ x in D, e x ∂p.law) = ∑ n ∈ sizes r u, ∫ x in D ∩ cross s u n, e x ∂p.law := by
  have dis : PairwiseDisjoint (↑(sizes r u) : Set ℕ) (fun i => D ∩ cross s u i) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => ne (cross_eq a.2 b.2)
  rw [←integral_biUnion_finset _ (fun i _ => md.inter (cross_meas s u i)) dis
    (fun _ _ => it.integrableOn),←Set.inter_iUnion₂,cross_cover r hu,Set.inter_univ]

include r

theorem cross_test (hu : 0 ≤ u) (it : Integrable e p.law)
    (step : ∀ (n : ℕ) (z : Path A), z ∈ cross s u n →
      0 ≤ ∫ y in (Grid.history A m n).atPoint z, e y ∂p.law
        ∨ z ∉ (Grid.past A m).atPoint x) :
    0 ≤ ∫ y in (Grid.past A m).atPoint x, e y ∂p.law := by
  have md := (Grid.past A m).meas x
  rw [cross_integral r p hu md it]
  refine Finset.sum_nonneg fun i _ => ?_
  let Q := Grid.history A m i
  let D := (Grid.past A m).atPoint x ∩ cross s u i
  rw [Q.integral_sum p.law (md.inter (cross_meas s u i)) it]
  refine Finset.sum_nonneg fun H hH => ?_
  rcases (D ∩ H).eq_empty_or_nonempty with miss | ⟨z,hz⟩
  · rw [miss,setIntegral_empty]
  have eq := Q.eq_of_mem hH hz.2
  have sub : H ⊆ D := by
    rw [←eq]
    intro y hy
    refine ⟨?_,cross_stable hz.1.2 (history_word hy)⟩
    rw [←(Grid.past A m).stable hz.1.1]
    exact history_past hy
  rw [inter_eq_self_of_subset_right sub,←eq]
  exact (step i z hz.1.2).resolve_right (not_not.mpr hz.1.1)

theorem propagate (hu : 0 ≤ u) (it : Integrable e p.law) {a : ℝ}
    (X C : Cells (Path A))
    (step : ∀ (n : ℕ) (z : Path A), z ∈ cross s u n →
      let H := (Grid.history A m n).atPoint z
      p.law.real H * a ≤ entropy p.law H X C + ∫ y in H, e y ∂p.law) :
    let D := (Grid.past A m).atPoint x
    p.law.real D * a ≤ entropy p.law D X C + ∫ y in D, e y ∂p.law := by
  let D := (Grid.past A m).atPoint x
  have ok := score_integrable p.law D X C
  let f := fun y => score p.law D X C y + e y - a
  have form (B : Set (Path A)) :
      (∫ y in B, f y ∂p.law) =
        ((∫ y in B, score p.law D X C y ∂p.law) + ∫ y in B, e y ∂p.law) - p.law.real B*a := by
    have int : Integrable (fun y => score p.law D X C y + e y) p.law := ok.add it
    unfold f
    rw [integral_sub int.integrableOn (integrable_const a),
      integral_add ok.integrableOn it.integrableOn,setIntegral_const,smul_eq_mul]
  suffices 0 ≤ ∫ y in D, f y ∂p.law by
    rw [form] at this
    exact sub_nonneg.mp this
  refine cross_test r p (m:=m) (x:=x) (e:=f) hu ((ok.add it).sub (integrable_const a)) fun n z hz => ?_
  by_cases inc : z ∈ D
  · left
    rw [form]
    refine sub_nonneg.mpr ((step n z hz).trans (add_le_add ?_ le_rfl))
    have sub : (Grid.history A m n).atPoint z ⊆ D := by
      unfold D
      rw [←(Grid.past A m).stable inc]
      exact fun _ hy => history_past hy
    exact predict p.law ((Grid.history A m n).meas z) ((Grid.past A m).meas x)
      sub X (fun _ => Subset.rfl)
  exact Or.inr inc

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! A conditional list may be localized on both sides of a prefix cell.
The same counting lemma handles physical and translated atlas grids. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {Ω K : Type*} [MeasurableSpace Ω] [Nonempty Ω] [Fintype K]
    (μ : Measure Ω) [IsFiniteMeasure μ] {B : Set Ω} {X Y : Cells Ω} {w k : ℕ}

theorem box_price (mb : MeasurableSet B) (g : Ω → K → ℤ) (w : ℕ)
    (read : ∀ x y, y ∈ X.atPoint x ↔ g y = g x)
    (near : ∀ x ∈ B, ∀ y ∈ B, y ∈ Y.atPoint x → ∀ i, g x i ≤ g y i + (w:ℤ)) :
    entropy μ B X Y ≤ μ.real B * Natural.fee K w := by
  let Z := Y.pair (Cells.flag B mb)
  have eq : entropy μ B X Y = entropy μ B X Z := by
    unfold entropy
    refine setIntegral_congr_fun mb fun x hx => ?_
    have cell : B ∩ Z.atPoint x = B ∩ Y.atPoint x := by
      ext y
      simp [Z,Cells.pair,Cells.flag,hx,and_comm]
    simp only [score,pointCost,pair,←inter_assoc,cell]
  rw [eq]
  apply price_on μ mb (show 0 < Natural.options K w by unfold Natural.options; positivity)
  intro x hx
  let U (e : K → Fin (2*w+1)) := {z | g z = fun i => g x i + ((e i).val:ℤ) - (w:ℤ)}
  refine ⟨Finset.univ.image U,Finset.card_image_le.trans ?_,?_⟩
  · simp [Natural.options]
  intro y hy
  have localY : y ∈ B := by simpa [Cells.flag,hx] using hy.2
  have reverse : x ∈ Y.atPoint y := by rw [Y.stable hy.1]; exact Y.mem x
  have a := near x hx y localY hy.1
  have b := near y localY x hx reverse
  let e : K → Fin (2*w+1) := fun i =>
    ⟨(g y i + (w:ℤ) - g x i).toNat,by have := b i; omega⟩
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  have code : g y = fun i => g x i + ((e i).val:ℤ) - (w:ℤ) := by
    funext i
    have := a i
    dsimp only [e]
    omega
  ext z
  rw [read,code]
  rfl

theorem mesh_price (mb : MeasurableSet B) (f : Ω → Space K) (k w : ℕ)
    (read : ∀ x y, y ∈ X.atPoint x ↔
      (Natural.grid K).cell k (f y) = (Natural.grid K).cell k (f x))
    (near : ∀ x ∈ B, ∀ y ∈ B, y ∈ Y.atPoint x → (2:ℝ)^k * dist (f x) (f y) ≤ w) :
    entropy μ B X Y ≤ μ.real B * Natural.fee K w :=
  box_price μ mb _ w read fun x hx y hy hit => Natural.neighbor (near x hx y hy hit)

variable {A I : Type*} [MeasurableSpace A] [Nonempty A] [Fintype I] (p : Process A)
    {H : Set (Path A)} {C : Cells (Path A)}

theorem atlas_price (mh : MeasurableSet H) (g : Coding A I) (θ : ℝ) (k w : ℕ)
    (near : ∀ x ∈ H, ∀ y ∈ H, y ∈ C.atPoint x → g.within x y (w*period k)) :
    entropy p.law H (g.cell θ k) C ≤ p.law.real H * Natural.fee I w :=
  box_price p.law mh (g.label θ k) w (fun _ _ => Iff.rfl)
    fun x hx y hy hit i => Angles.neighbor (near x hx y hy hit i)

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! A fixed prefix turns a tested projection into a rotation of the
same projection on the tail. This preserves the desired entropy slope. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
open Reverse
variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}

def rotate (a : RatioMark K) (u : Mode K) : Mode K :=
  ⟨a.unitaryPart.symm u.val,by
    rcases u.property with h|h
    · left; rw [h,map_zero]
    right
    rw [LinearIsometryEquiv.norm_map,h]⟩

theorem slope_rotate (D δ : ℝ) (a : RatioMark K) (u : Mode K) :
    slope D δ (rotate a u) = slope D δ u := by
  simp [slope,rotate]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem cross_level {P : ℝ} (hu : 0 ≤ P) (hit : x ∈ cross s P n)
    (enough : P + r.hi ≤ (l:ℝ)) : Natural.L s n x ≤ l := by
  rw [Natural.floor]
  exact Nat.floor_le_of_le ((cross_band r hu hit).2.trans enough)

theorem pull_price (mZ : MeasurableSet Z) (sub : Z ⊆ (words A n).atPoint x)
    (depth : Natural.L s n x + k ≤ l) (u : Mode K) :
    entropy p.law Z (Grid.moved (actualGrid r norm k (rotate (multiply s n x) u)) n)
      (actualGrid r norm l u) ≤ p.law.real Z * Natural.fee K (Packet.resolution K) := by
  let v := rotate (multiply s n x) u
  apply mesh_price p.law mZ (fun y => Past.observed r norm v (shift n y)) k (Packet.resolution K)
    (fun _ _ => Iff.rfl)
  intro y hy z hz same
  have ey : block 0 n y = block 0 n x := sub hy
  have ez : block 0 n z = block 0 n x := sub hz
  have depthY : Natural.L s n y + k ≤ l := by
    rw [Natural.L,multiply_depends s _ ey]
    exact depth
  have a := view_pull r norm u.val (ez.trans ey.symm) depthY same
  rw [multiply_depends s _ ey,dist_comm] at a
  exact a.trans (Nat.le_ceil _)

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! The coarse charge on a prefix and the price of recovering a
projected reading from the full physical cell are bounded constants. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
open Reverse
variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)

def ambient (K : Type*) [Fintype K] : Mode K := ⟨0,Or.inl rfl⟩

theorem ambient_eq (z : Space K) : Packet.view (ambient K) z = z := by
  simp [Packet.view,ambient,project]

theorem slope_ambient (D δ : ℝ) : slope D δ (ambient K) = D := if_pos rfl

include h

theorem width_atlas {θ : ℝ} (same : y ∈ ((readings r norm T).cell θ j).atPoint x) :
    dist (Natural.code r norm x) (Natural.code r norm y) ≤ 2*period j :=
  (MetricCode.view r norm h).lower x y _ (period_pos j).le (Coding.within_of_cell same)

theorem from_atlas (mZ : MeasurableSet Z) (j : ℕ) (u : Mode K) (θ : ℝ) :
    entropy p.law Z (actualGrid r norm j u) ((readings r norm T).cell θ j) ≤
      p.law.real Z * Natural.fee K 4 := by
  apply mesh_price p.law mZ (Past.observed r norm u) j 4 (fun _ _ => Iff.rfl)
  intro x _ y _ hy
  have near := (view_dist u _ _).trans (mul_le_mul_of_nonneg_left
    (width_atlas r norm h hy) (by norm_num : (0:ℝ) ≤ 2))
  refine le_trans (mul_le_mul_of_nonneg_left near (by positivity)) ?_
  push_cast
  linarith only [TestGeometry.cancel_period j]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] h in
theorem scaled_word (same : block 0 n y = block 0 n x) :
    dist (Natural.code r norm x) (Natural.code r norm y) =
      (multiply s n x).ratio * dist (Natural.code r norm (shift n x))
        (Natural.code r norm (shift n y)) :=
  common_distance r norm n x y same

theorem coarse (mZ : MeasurableSet Z) (sub : Z ⊆ (words A n).atPoint x)
    (start : (j:ℝ) ≤ front s x n) (θ : ℝ) :
    entropy p.law Z ((readings r norm T).cell θ j) (blank _) ≤
      p.law.real Z * Natural.fee ↥T 2 := by
  apply atlas_price p mZ _ θ j 2
  intro y hy z hz _ i
  have ey : block 0 n y = block 0 n x := sub hy
  have ez : block 0 n z = block 0 n x := sub hz
  have a : (multiply s n x).ratio ≤ period j := by
    rw [Probe.ratio_time]
    exact tolerance_anti start
  have b : dist (Natural.code r norm (shift n y)) (Natural.code r norm (shift n z)) ≤ 2 := by
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [code_bound r norm (shift n y),code_bound r norm (shift n z)]
  refine le_trans ((MetricCode.view r norm h).upper y z i) ?_
  change dist (Natural.code r norm y) (Natural.code r norm z) ≤ _
  rw [scaled_word r norm (ez.trans ey.symm),multiply_depends s _ ey]
  push_cast
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul a b dist_nonneg (period_pos _).le

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Localize a scale interval at its first crossing. The coarsening and
the return from the projected tail cost only the two endpoint lists. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows

theorem chain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {B : Set Ω} (mb : MeasurableSet B) (X Y Z : Cells Ω) :
    entropy μ B X Z ≤ entropy μ B X Y + entropy μ B Y Z := by
  have refines : (Z.pair Y).refines Y := fun _ => inter_subset_right
  linarith only [balance μ B X Z Y,entropy_nonneg μ mb Y (Z.pair X),
    entropy_mono μ mb X refines]

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
open Reverse
variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)
variable {e : Path A → ℝ} {D δ : ℝ}

def toll (T : Finset (Axis K)) := Natural.fee K (Packet.resolution K) + Natural.fee ↥T 2

include h

theorem local_step (it : Integrable e p.law) (start : Start r norm p D δ k e)
    (m : ℕ) (hit : x ∈ cross s j n) (u : Mode K) (θ : ℝ) :
    let H := (Grid.history A m n).atPoint x
    p.law.real H * (slope D δ u * k - toll T) ≤
      entropy p.law H (actualGrid r norm (j+(k+⌈r.hi⌉₊)) u) ((readings r norm T).cell θ j) +
        ∫ y in H, residual r j e y ∂p.law := by
  let H := (Grid.history A m n).atPoint x
  let X := actualGrid r norm (j+(k+⌈r.hi⌉₊)) u
  let C := (readings r norm T).cell θ j
  let v := rotate (multiply s n x) u
  let Y := Grid.moved (actualGrid r norm k v) n
  have mh : MeasurableSet H := (Grid.history A m n).meas x
  have sub : H ⊆ (words A n).atPoint x := fun _ hy => history_word hy
  have depth : Natural.L s n x ≤ j+⌈r.hi⌉₊ := by
    apply cross_level r (Nat.cast_nonneg j) hit
    rw [Nat.cast_add]
    exact add_le_add le_rfl (Nat.le_ceil _)
  have price : entropy p.law H Y (blank _) ≤
      entropy p.law H X C + p.law.real H * toll T := by
    have fine : entropy p.law H Y X ≤ p.law.real H * Natural.fee K (Packet.resolution K) :=
      pull_price r norm p mh sub (by omega) u
    have cheap := coarse r norm p h mh sub hit.1 θ
    unfold toll
    rw [mul_add]
    linarith only [chain p.law mh Y X (blank _),chain p.law mh X C (blank _),fine,cheap]
  have same : (∫ y in H, e (shift n y) ∂p.law) = ∫ y in H, residual r j e y ∂p.law :=
    setIntegral_congr_fun mh fun _ hy =>
      (residual_on r (Nat.cast_nonneg j) (cross_stable hit (sub hy))).symm
  have left := start_at p r norm it start m n x v
  change p.law.real H * (slope D δ v * k) ≤
    entropy p.law H Y (blank _) + ∫ y in H, e (shift n y) ∂p.law at left
  rw [show slope D δ v = slope D δ u from slope_rotate _ _ _ _,same] at left
  dsimp only
  rw [mul_sub]
  linarith only [left,price]

theorem step (it : Integrable e p.law) (nn : ∀ᵐ x ∂p.law, 0 ≤ e x)
    (start : Start r norm p D δ k e) (m j : ℕ) (x : Path A) (u : Mode K) (θ : ℝ) :
    let B := (Grid.past A m).atPoint x
    p.law.real B * (slope D δ u * k - toll T) ≤
      entropy p.law B (actualGrid r norm (j+(k+⌈r.hi⌉₊)) u) ((readings r norm T).cell θ j) +
        ∫ y in B, residual r j e y ∂p.law :=
  propagate r p (Nat.cast_nonneg j) (residual_cost r p (Nat.cast_nonneg j) it nn).1 _ _
    (fun _ _ hit => local_step r norm p h it start m hit u θ)

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! The same integrable loss controls every finite past, every normal,
and every fixed translate of the coarse grid. No past or normal is
chosen until the loss has been fixed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
open Reverse
variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)
variable {e : Path A → ℝ} {D δ : ℝ}

def Supports (T : Finset (Axis K)) (D δ : ℝ) (j k : ℕ) (e : Path A → ℝ) :=
  ∀ (m : ℕ) (x : Path A) (θ : ℝ),
    let H := (Grid.past A m).atPoint x
    let C := (readings r norm T).cell θ j
    (∀ u : Mode K, p.law.real H * (slope D δ u * k) ≤
      entropy p.law H (actualGrid r norm (j+k) u) C + ∫ y in H, e y ∂p.law) ∧
    p.law.real H * (D * k) ≤
      entropy p.law H ((readings r norm T).cell θ (j+k)) C + ∫ y in H, e y ∂p.law

def charge (T : Finset (Axis K)) (D δ : ℝ) :=
  max 0 (max D (D-1+2*δ) * ⌈r.hi⌉₊ + toll T) + Natural.fee K 4

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem charge_nn (D δ : ℝ) : 0 ≤ charge r T D δ :=
  add_nonneg (le_max_left _ _) (Grid.list_price_nonneg (by unfold Natural.options; positivity))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem absorb (u : Mode K) :
    slope D δ u * ((k+⌈r.hi⌉₊:ℕ):ℝ) + Natural.fee K 4 ≤
      slope D δ u * k - toll T + charge r T D δ := by
  have a : slope D δ u ≤ max D (D-1+2*δ) := by
    unfold slope
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  have b := (add_le_add (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) ⌈r.hi⌉₊))
    (le_refl (toll T))).trans (le_max_right 0 _)
  unfold charge
  rw [Nat.cast_add]
  linarith only [b]

include h in
theorem supports (it : Integrable e p.law) (nn : ∀ᵐ x ∂p.law, 0 ≤ e x)
    (start : Start r norm p D δ k e) (j : ℕ) :
    Supports r norm p T D δ j (k+⌈r.hi⌉₊) (fun y => residual r j e y + charge r T D δ) := by
  intro m z θ
  let B := (Grid.past A m).atPoint z
  let F := (readings r norm T).cell θ (j+(k+⌈r.hi⌉₊))
  let C := (readings r norm T).cell θ j
  let X := actualGrid r norm (j+(k+⌈r.hi⌉₊))
  have i := (residual_cost r p (Nat.cast_nonneg j) it nn).1
  have mb : MeasurableSet B := (Grid.past A m).meas z
  have a (u : Mode K) :
      p.law.real B * (slope D δ u * ((k+⌈r.hi⌉₊:ℕ):ℝ)) + p.law.real B * Natural.fee K 4 ≤
        entropy p.law B (X u) C + ∫ y in B, residual r j e y + charge r T D δ ∂p.law := by
    rw [integral_add i.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
      ←mul_add,←add_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (absorb r (T:=T) u) measureReal_nonneg) ?_
    rw [mul_add]
    exact add_le_add (step r norm p h it nn start m j z u θ) le_rfl
  constructor
  · exact fun u => le_trans (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg
      (Grid.list_price_nonneg (by unfold Natural.options; positivity)))) (a u)
  have ambientCost := a (ambient K)
  rw [slope_ambient] at ambientCost
  have fine : entropy p.law B (X (ambient K)) F ≤ p.law.real B * Natural.fee K 4 :=
    from_atlas r norm p h mb _ _ θ
  dsimp only
  linarith only [ambientCost,fine,chain p.law mb (X (ambient K)) F C]

end Windows
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform two-endpoint entropy estimates under a strict invariant-quotient
gap. The full and projected lower tests apply simultaneously to every
discrete history, every direction and every grid translation. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
open Reverse
variable {k n j m l : ℕ} {Z : Set (Path A)} {x y : Path A}
variable {T : Finset (Axis K)} (h : detects T)

def Uniform (T : Finset (Axis K)) (D δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ,
    (∀ θ : ℝ, entropy p.law univ ((readings r norm T).cell θ (j+k))
      ((readings r norm T).cell θ j) ≤ (D+ε)*k) ∧
    ∃ e : Path A → ℝ, Integrable e p.law ∧ (∀ᵐ y ∂p.law, 0 ≤ e y) ∧
      (∫ y, e y ∂p.law) ≤ ε*k ∧ Supports r norm p T D δ j k e

include h

theorem uniform {δ : ℝ} (input : Past.profile p r norm (dim r norm p) δ) :
    Uniform r norm p T (dim r norm p) δ := by
  let D := dim r norm p
  let C := charge r T D δ
  have cost : 0 ≤ C := charge_nn r D δ
  have pm := mult_pos r
  intro ε he
  have hh := half_pos he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (starts r norm p input (div_pos hh pm))
  obtain ⟨L,_,pay⟩ := Frames.Pace.stretch C hh
  filter_upwards [upper r norm p h he,eventually_ge_atTop (N+⌈r.hi⌉₊),
    eventually_ge_atTop L] with k up large enough j
  refine ⟨up j,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show ⌈r.hi⌉₊ ≤ k by omega)
  rw [Nat.add_comm ⌈r.hi⌉₊ n] at *
  obtain ⟨e,it,nn,avg,good⟩ := hN n (by omega)
  obtain ⟨ok,nonneg,le⟩ := residual_cost r p (Nat.cast_nonneg j) it nn
  refine ⟨fun y => residual r j e y + C,ok.add (integrable_const _),
    nonneg.mono fun _ hv => add_nonneg hv cost,?_,supports r norm p h it nn good j⟩
  rw [integral_add ok (integrable_const _),integral_const,probReal_univ,one_smul]
  have a := le.trans (mul_le_mul_of_nonneg_left avg pm.le)
  rw [←mul_assoc,mul_div_cancel₀ _ pm.ne'] at a
  have b := pay.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr enough) hh.le)
  have d := a.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right n ⌈r.hi⌉₊)) hh.le)
  linarith only [b,d]

theorem of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p)) :
    ∃ δ : ℝ, 0 < δ ∧ Uniform r norm p T (dim r norm p) δ := by
  obtain ⟨δ,pos,full⟩ := profile_of_strict r norm p hp gap
  exact ⟨δ,pos,uniform r norm p h full⟩

end Windows
end CutOverlaps.Dictionary.MetricCode
end
