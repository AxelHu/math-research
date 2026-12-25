import CutOverlaps.ExperimentSplit
import CutOverlaps.RotationRecord
import CutOverlaps.TwoEnds

/-! A deterministic multiplicity estimate used at both ends of
a window of admissible times. No independence is involved. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse

variable {Ω : Type*} {S : Finset ℕ} {E : ℕ → Set Ω} {M : ℝ}

def overlap (S : Finset ℕ) (E : ℕ → Set Ω) (M : ℝ) :=
  ∀ x, ∑ i ∈ S, bit (E i) x ≤ M

theorem overlap.count {h u d : ℝ} (pos : 0 < d)
    (time : Ω → ℕ → ℝ)
    (sep : ∀ x (i j : ℕ), i ≤ j → d * ((j:ℝ) - i) ≤ time x j - time x i)
    (paid : ∀ i ∈ S, ∀ x ∈ E i, time x i ∈ Icc u (u+h)) :
    overlap S E ((⌈h/d⌉₊:ℝ)+1) := by
  intro x
  let I := S.filter (fun i => x ∈ E i)
  have eq : ∑ i ∈ S, bit (E i) x = (I.card : ℝ) := by
    rw [show (I.card:ℝ) = ∑ _ ∈ I, (1:ℝ) by simp,Finset.sum_filter]
    simp [bit,Set.indicator]
  rw [eq]
  rcases I.eq_empty_or_nonempty with e | live
  · simp only [e,Finset.card_empty,Nat.cast_zero]
    positivity
  let m := I.min' live
  have hmem : m ∈ I := I.min'_mem live
  obtain ⟨hm,good⟩ := Finset.mem_filter.mp hmem
  have sub : I ⊆ Finset.Icc m (m+⌈h/d⌉₊) := by
    intro j hj
    have le : m ≤ j := I.min'_le j hj
    obtain ⟨atj,hx⟩ := Finset.mem_filter.mp hj
    have bound : (j:ℝ) - m ≤ h/d := by
      rw [le_div_iff₀ pos]
      linarith only [sep x m j le,(paid m hm x good).1,(paid j atj x hx).2]
    have step := bound.trans (Nat.le_ceil _)
    rw [Finset.mem_Icc]
    refine ⟨le,?_⟩
    exact_mod_cast (show (j:ℝ) ≤ m + (⌈h/d⌉₊:ℝ) by linarith only [step])
  have result := Finset.card_le_card sub
  rw [Nat.card_Icc] at result
  exact_mod_cast (show I.card ≤ ⌈h/d⌉₊ + 1 by omega)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem overlap.cost (h : overlap S E M) (me : ∀ i ∈ S, MeasurableSet (E i))
    {B : Set Ω} :
    ∑ i ∈ S, μ.real (E i ∩ B) ≤ M * μ.real B := by
  have it (i) (hi : i ∈ S) : Integrable (bit (E i)) (μ.restrict B) :=
    (bit_integrable μ (me i hi)).integrableOn
  have a := integral_mono (integrable_finset_sum S it) (integrable_const M)
    (show (fun x => ∑ i ∈ S, bit (E i) x) ≤ fun _ => M from h)
  rw [integral_finset_sum S it,setIntegral_const,smul_eq_mul,mul_comm] at a
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) a
  intro i hi
  rw [bit_mean _ (me i hi),Measure.real,Measure.real,Measure.restrict_apply (me i hi)]


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Every admissible duration k may be seen either from the
target's left boundary or from its endpoint n+k. Recenter each
term by stationarity and use the opposite multiplicity bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse

variable {A : Type*} [MeasurableSpace A]

structure Window (A : Type*) [MeasurableSpace A] (n : ℕ) (M : ℝ) where
  S : Finset ℕ
  watch : ℕ → Set (Path A)
  meas : ∀ k ∈ S, MeasurableSet (watch k)
  forward : overlap S watch M
  backward : overlap S (fun k => shift (-((n:ℤ)+k)) ⁻¹' watch k) M

namespace Window
variable {n : ℕ} {M : ℝ} (w : Window A n M) (p : Process A) {B F : Set (Path A)}

def reach (F : Set (Path A)) :=
  ⋃ k ∈ w.S, w.watch k ∩ shift ((n:ℤ)+k) ⁻¹' F

def terminal (B : Set (Path A)) :=
  ⋃ k ∈ w.S, shift (-((n:ℤ)+k)) ⁻¹' (w.watch k ∩ B)

theorem reach_meas (mF : MeasurableSet F) : MeasurableSet (w.reach F) :=
  MeasurableSet.biUnion w.S.countable_toSet fun k hk =>
    (w.meas k hk).inter (mF.preimage (measurable_shift _))

theorem terminal_meas (mB : MeasurableSet B) : MeasurableSet (w.terminal B) :=
  MeasurableSet.biUnion w.S.countable_toSet fun k hk =>
    ((w.meas k hk).inter mB).preimage (measurable_shift _)

theorem terminal_bound (mB : MeasurableSet B) :
    p.law.real (w.terminal B) ≤ M * p.law.real B := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (w.forward.cost p.law w.meas (B := B))
  intro k hk
  exact p.shift_measure ((w.meas k hk).inter mB) _

theorem reach_bound (mB : MeasurableSet B) (mF : MeasurableSet F) :
    p.law.real (w.reach F ∩ B) ≤ M * p.law.real (w.terminal B ∩ F) := by
  have sub : w.reach F ∩ B ⊆
      ⋃ k ∈ w.S, (w.watch k ∩ shift ((n:ℤ)+k) ⁻¹' F) ∩ B := by
    rintro x ⟨hx,hb⟩
    obtain ⟨k,hk,e⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,hk,e,hb⟩
  refine ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)).trans ?_
  have meas (k) (hk : k ∈ w.S) :=
    (w.meas k hk).preimage (measurable_shift (-((n:ℤ)+k)))
  refine le_trans (Finset.sum_le_sum ?_) (w.backward.cost p.law meas (B := w.terminal B ∩ F))
  intro k hk
  rw [← p.shift_measure (((w.meas k hk).inter
    (mF.preimage (measurable_shift _))).inter mB) (-((n:ℤ)+k))]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨⟨hx,hy⟩,hz⟩
  refine ⟨hx,mem_iUnion₂.mpr ⟨k,hk,hx,hz⟩,?_⟩
  change shift ((n:ℤ)+k) (shift (-((n:ℤ)+k)) x) ∈ F at hy
  change ((shift ((n:ℤ)+k)) ∘ (shift (-((n:ℤ)+k)))) x ∈ F at hy
  rwa [←shift_add,neg_add_cancel,shift_zero,id_eq] at hy

end Window

end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Prefix and suffix durations use the actual logarithmic
contractions, before rounding. Both clocks have bounded gaps. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
open Lags
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

abbrev front (s : A → RatioMark K) := time (RatioMark.timeOf s)

def rear (s : A → RatioMark K) (x : Path A) (i : ℕ) :=
  front s (shift (-(i:ℤ)) x) i

theorem front_add (x : Path A) (i j : ℕ) :
    front s x (i+j) = front s x i + front s (shift i x) j := by
  rw [front,time,Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp [shift,add_comm]

theorem rear_add (x : Path A) (i j : ℕ) :
    rear s x (i+j) = rear s x i + front s (shift (-((i:ℤ)+j)) x) j := by
  rw [rear,Nat.cast_add,show i+j = j+i by omega,front_add,add_comm]
  congr 1
  change front s ((shift (j:ℤ) ∘ shift (-((i:ℤ)+j))) x) i = _
  rw [←shift_add,show -((i:ℤ)+j)+j = -i by omega]
  rfl

theorem front_same {x y : Path A} {i : ℕ}
    (agree : ∀ h : ℕ, h < i → x h = y h) : front s x i = front s y i :=
  Finset.sum_congr rfl fun j hj => congrArg (RatioMark.timeOf s) (agree j (Finset.mem_range.mp hj))

include r
theorem front_bound (x : Path A) {i j : ℕ} (le : i ≤ j) :
    r.lo * ((j:ℝ) - i) ≤ front s x j - front s x i ∧
    front s x j - front s x i ≤ r.hi * ((j:ℝ) - i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [front_add,Nat.cast_add,add_sub_cancel_left,add_sub_cancel_left]
  exact Natural.duration r k _

theorem rear_bound (x : Path A) {i j : ℕ} (le : i ≤ j) :
    r.lo * ((j:ℝ) - i) ≤ rear s x j - rear s x i ∧
    rear s x j - rear s x i ≤ r.hi * ((j:ℝ) - i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [rear_add,Nat.cast_add,add_sub_cancel_left,add_sub_cancel_left]
  exact Natural.duration r k _

theorem reaches (x : Path A) {u : ℝ} (hu : 0 ≤ u) :
    ∃ k, front s x k ∈ Icc u (u+r.hi) := by
  have h : ∃ k, u ≤ front s x k := by
    refine ⟨⌈u/r.lo⌉₊,le_trans ?_ (Natural.duration r _ _).1⟩
    rw [mul_comm]
    exact (div_le_iff₀ r.positive).mp (Nat.le_ceil _)
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero =>
    simpa [front,time] using add_nonneg hu (r.positive.le.trans r.ordered)
  | succ k =>
    have low : front s x k < u := lt_of_not_ge (Nat.find_min h (show k < Nat.find h by omega))
    have up := (front_bound r x (Nat.le_succ k)).2
    push_cast at up
    linarith only [low,up]


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! A window contains every crossing, without choosing a
particular duration in the presence of several admissible ones. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

def multiplicity := (⌈r.hi / r.lo⌉₊:ℝ)+1

theorem mult_pos : 0 < multiplicity r := by unfold multiplicity; positivity

def sizes (u : ℝ) := Finset.range (⌈(u+r.hi)/r.lo⌉₊ + 1)

def band (n : ℕ) (u : ℝ) (k : ℕ) :=
  {x : Path A | front s (shift n x) k ∈ Icc u (u+r.hi)}

theorem band_size {n k : ℕ} {u : ℝ} {x : Path A} (h : x ∈ band r n u k) :
    k ∈ sizes r u := by
  have hk : (k:ℝ) ≤ (u+r.hi)/r.lo := by
    rw [le_div_iff₀ r.positive,mul_comm]
    exact (Natural.duration r k (shift n x)).1.trans h.2
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hk.trans (Nat.le_ceil _)))

theorem band_rear {n k : ℕ} {u : ℝ} {x : Path A} :
    shift (-((n:ℤ)+k)) x ∈ band r n u k ↔ rear s x k ∈ Icc u (u+r.hi) := by
  change front s ((shift (n:ℤ) ∘ shift (-((n:ℤ)+k))) x) k ∈ Icc u (u+r.hi) ↔ _
  rw [←shift_add,show -((n:ℤ)+k)+n = -k by omega]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem front_meas (k : ℕ) : Measurable (fun x => front s x k) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (RatioMark.timeOf s)).comp (measurable_pi_apply (i:ℤ))

def window (n : ℕ) (u : ℝ) : Window A n (multiplicity r) where
  S := sizes r u
  watch := band r n u
  meas k _ := ((front_meas (s := s) k).comp (measurable_shift (n:ℤ))) measurableSet_Icc
  forward := overlap.count (u := u) (h := r.hi) r.positive (fun x => front s (shift n x))
    (fun x _ _ h => (front_bound r (shift n x) h).1) (fun _ _ _ h => h)
  backward := overlap.count (u := u) (h := r.hi) r.positive (rear s)
    (fun x _ _ h => (rear_bound r x h).1) (fun k _ x h => (band_rear r (u := u) (n := n) (x := x) (k := k)).mp h)


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Earlier trials in one spacing class can be decided from
the suffix after the current target, even when the duration
crossing the chosen loss is not unique. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

def reads (n : ℕ) (B : Set (Path A)) :=
  ∀ x y, block 0 n x = block 0 n y → (x ∈ B ↔ y ∈ B)

theorem band_later {n : ℕ} {u : ℝ} {k : ℕ} : later n (band r n u k) := by
  intro x y agree
  have e : front s (shift n x) k = front s (shift n y) k :=
    front_same fun h _ => agree _ (by omega)
  simp only [band,mem_setOf_eq,e]

theorem room {u v : ℝ} {n k t : ℕ} {x : Path A}
    (gap : v + r.hi * (n+1:ℝ) < u)
    (hit : x ∈ band r n u k)
    (old : shift (-((n:ℤ)+t)) (shift ((n:ℤ)+k) x) ∈ band r n v t) :
    n + t ≤ k := by
  let z := shift ((n:ℤ)+k) x
  have a : u ≤ rear s z k := by
    have e : shift (-((n:ℤ)+k)) z = x := by
      change ((shift (-((n:ℤ)+k))) ∘ shift ((n:ℤ)+k)) x = _
      rw [←shift_add,add_neg_cancel,shift_zero,id_eq]
    exact ((band_rear r (x := z) (n := n)).mp (e.symm ▸ hit)).1
  have b : rear s z t ≤ v+r.hi := ((band_rear r).mp old).2
  by_contra! h
  have d := (rear_bound r z (Nat.le_add_right t n)).2
  have e := (rear_bound r z (show k ≤ t+n by omega)).1
  have nn : 0 ≤ r.lo * (((t+n:ℕ):ℝ)-k) :=
    mul_nonneg r.positive.le (sub_nonneg.mpr (by exact_mod_cast (show k ≤ t+n by omega)))
  push_cast at d
  linarith only [gap,a,b,d,nn.trans e]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem old_transfer {u v : ℝ} {n : ℕ} {B : Set (Path A)}
    (gap : v + r.hi * (n+1:ℝ) < u) (read : reads n B)
    {x y : Path A} (agree : ∀ i, (n:ℤ) ≤ i → x i = y i)
    (h : x ∈ (window r n u).reach ((window r n v).terminal B)) :
    y ∈ (window r n u).reach ((window r n v).terminal B) := by
  obtain ⟨k,hk,hx,old⟩ := mem_iUnion₂.mp h
  obtain ⟨t,ht,hw,hb⟩ := mem_iUnion₂.mp old
  have enough := room r gap (k := k) (t := t) (x := x) hx hw
  let f := shift (A := A) (-((n:ℤ)+t)) ∘ shift ((n:ℤ)+k)
  have eq : ∀ i, (0:ℤ) ≤ i → f x i = f y i :=
    fun i _ => agree (i+ -((n:ℤ)+t)+((n:ℤ)+k)) (by omega)
  have hy := ((band_later r (k := k) (u := u) (n := n)) _ _ agree).mp hx
  have ht' := ((band_later r (k := t) (u := v) (n := n)).zero _ _ eq).mp hw
  have same : block 0 n (f x) = block 0 n (f y) := funext fun i => eq _ (by omega)
  exact mem_iUnion₂.mpr ⟨k,hk,hy,mem_iUnion₂.mpr ⟨t,ht,ht',(read _ _ same).mp hb⟩⟩

theorem old_later {u v : ℝ} {n : ℕ} {B : Set (Path A)}
    (gap : v + r.hi * (n+1:ℝ) < u) (read : reads n B) :
    later n ((window r n u).reach ((window r n v).terminal B)) :=
  fun _ _ agree => ⟨old_transfer r gap read agree,
    old_transfer r gap read (fun i h => (agree i h).symm)⟩


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Freeze a target in the two-cut experiment, including for
events that depend on the past to the left of that target. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}

def pin (v : Word A n) (z : Path A × Future A) :=
  splice 0 (z.1,attach n (extend v,z.2))

omit [MeasurableSingletonClass A] [Fintype A] in
theorem pin_meas (v : Word A n) : Measurable (pin v) :=
  (measurable_splice 0).comp (measurable_fst.prodMk
    ((measurable_attach n).comp (measurable_const.prodMk measurable_snd)))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem pin_event (v : Word A n) (x : Path A) (B : Set (Path A)) :
    attach n ⁻¹' (Prod.mk x ⁻¹' (splice 0 ⁻¹' (B ∩ wordEvent v))) =
      wordEvent v ×ˢ (Prod.mk x ⁻¹' (pin v ⁻¹' B)) := by
  ext ⟨w,y⟩
  change (splice 0 (x,attach n (w,y)) ∈ B ∧
    block 0 n (splice 0 (x,attach n (w,y))) = v) ↔
      block 0 n w = v ∧ pin v (x,y) ∈ B
  have eq : block 0 n (splice 0 (x,attach n (w,y))) = block 0 n w := by
    rw [← before_attach n w y]
    exact (show block 0 n (splice 0 (x,attach n (w,y))) = block 0 n (attach n (w,y)) from
      by simpa only [Nat.cast_zero] using after_splice 0 n x (attach n (w,y)))
  rw [eq,and_comm]
  apply and_congr_right
  intro hv
  have same : splice 0 (x,attach n (w,y)) = pin v (x,y) := by
    funext i
    by_cases left : i < 0
    · simp [pin,splice,left]
    by_cases endw : i < (n:ℤ)
    · have f := congrFun (hv.trans (read_extend v).symm) ⟨i.toNat,by omega⟩
      simp only [block,Nat.cast_zero,zero_add,Int.toNat_of_nonneg (not_lt.mp left)] at f
      simp [pin,splice,left,attach,endw,f]
    simp [pin,splice,left,attach,endw]
  rw [same]

omit [Fintype A] in
theorem pinned (v : Word A n) {B : Set (Path A)} (mb : MeasurableSet B) :
    (experiment p n (base p)).real (B ∩ wordEvent v) =
      wordProb p v * (p.law.prod (base p)).real (pin v ⁻¹' B) := by
  have m := (measurable_splice 0) (mb.inter (word_measurable v))
  have h := pin_meas v mb
  have f (x : Path A) :
      right p n (base p) (Prod.mk x ⁻¹' (splice 0 ⁻¹' (B ∩ wordEvent v))) =
      p.law (wordEvent v) * base p (Prod.mk x ⁻¹' (pin v ⁻¹' B)) := by
    have mx : Measurable (Prod.mk x : Path A → Path A × Path A) :=
      measurable_const.prodMk measurable_id
    rw [right,Measure.map_apply (measurable_attach n) (mx m),pin_event,Measure.prod_prod]
  rw [measureReal_def,experiment,Measure.map_apply (measurable_splice 0)
    (mb.inter (word_measurable v)),Measure.prod_apply m]
  simp_rw [f]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left h),←Measure.prod_apply h,
    ENNReal.toReal_mul]
  rfl


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! In the two-cut experiment the part strictly after the
word has its true marginal. The discarded mass estimate at a
kept word applies even when the tested event sees both ends. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem future_real {H : Set (Path A)} (late : later n H) (mh : MeasurableSet H) :
    (experiment p n (base p)).real H = p.law.real H := by
  have eq : splice (A := A) n ⁻¹' H = univ ×ˢ H := by
    ext ⟨x,y⟩
    change splice n (x,y) ∈ H ↔ x ∈ univ ∧ y ∈ H
    simp only [mem_univ,true_and]
    exact late _ _ fun i hi => by simp [splice,not_lt.mpr hi]
  rw [measureReal_def,late.mass mh,right_base,joint,Measure.map_apply (measurable_splice _) mh,
    eq,Measure.prod_prod,measure_univ,one_mul]
  rfl

omit [Fintype A] in
theorem independent_real (v : Word A n) {H : Set (Path A)}
    (late : later n H) (mh : MeasurableSet H) :
    (experiment p n (base p)).real (H ∩ wordEvent v) =
      p.law.real H * wordProb p v := by
  rw [measureReal_def,Grid.independent_tail v late mh,ENNReal.toReal_mul,
    ←measureReal_def,←measureReal_def,future_real p late mh,experiment_mass]
  rfl

omit [Fintype A] [Nonempty A] in
theorem transfer_word (v : Word A n) {E : Set (Path A)} (me : MeasurableSet E)
    {D σ : ℝ} (nn : 0 ≤ D)
    (keep : conditionalTail p (base p) D v ≤ σ) :
    (experiment p n (base p)).real (E ∩ wordEvent v) ≤
      D * p.law.real (E ∩ wordEvent v) + σ * wordProb p v := by
  let Q := experiment p n (base p)
  have eq : Q.real (wordEvent v) = wordProb p v := experiment_mass _ _ _ _
  refine (localized (experiment_ac p n (base p) Measure.AbsolutelyContinuous.rfl)
    nn (me.inter (word_measurable v)) inter_subset_right).trans (add_le_add le_rfl ?_)
  let T := high p.law Q D ∩ wordEvent v
  have le : Q.real T ≤ wordProb p v := (measureReal_mono inter_subset_right).trans_eq eq
  rcases (show 0 ≤ wordProb p v from measureReal_nonneg).eq_or_lt with h|h
  · rw [←h,mul_zero]
    exact le.trans_eq h.symm
  change Q.real T / Q.real (wordEvent v) ≤ σ at keep
  rw [eq] at keep
  exact (div_le_iff₀ h).mp keep


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! A high conditional chance to visit G survives the removal
of an earlier event H, provided H is visible from the suffix
and is small in the original law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
namespace Window
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}
variable {M : ℝ} (w : Window A n M) {G H : Set (Path A)}

def chance (G : Set (Path A)) (v : Word A n) :=
  (p.law.prod (base p)).real (pin v ⁻¹' w.reach G)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem before (nonneg : 0 ≤ M) (mh : MeasurableSet H) :
    p.law.real (w.reach H) ≤ M * p.law.real H := by
  have h := w.reach_bound p MeasurableSet.univ mh
  rw [inter_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) nonneg)

omit [Fintype A] in
theorem charge (v : Word A n) (mg : MeasurableSet G) (mh : MeasurableSet H)
    (late : later n (w.reach H)) {D σ : ℝ} (nn : 0 ≤ D) (nonneg : 0 ≤ M)
    (small : M * p.law.real H ≤ σ) (keep : conditionalTail p (base p) D v ≤ σ)
    (paid : 3 * σ ≤ w.chance p G v) :
    σ * wordProb p v ≤ D * p.law.real (w.reach (G \ H) ∩ wordEvent v) := by
  let Q := experiment p n (base p)
  have hit : 3 * σ * wordProb p v ≤ Q.real (w.reach G ∩ wordEvent v) := by
    unfold Q
    rw [pinned p v (w.reach_meas mg),mul_comm (wordProb p v)]
    exact mul_le_mul_of_nonneg_right paid measureReal_nonneg
  have split : w.reach G ∩ wordEvent v ⊆
      (w.reach H ∩ wordEvent v) ∪ (w.reach (G \ H) ∩ wordEvent v) := by
    rintro x ⟨hx,hv⟩
    obtain ⟨k,hk,atx,hg⟩ := mem_iUnion₂.mp hx
    by_cases hy : shift ((n:ℤ)+k) x ∈ H
    · exact Or.inl ⟨mem_iUnion₂.mpr ⟨k,hk,atx,hy⟩,hv⟩
    exact Or.inr ⟨mem_iUnion₂.mpr ⟨k,hk,atx,hg,hy⟩,hv⟩
  have old : Q.real (w.reach H ∩ wordEvent v) ≤ σ * wordProb p v :=
    (independent_real p v late (w.reach_meas mh)).trans_le
      (mul_le_mul_of_nonneg_right ((w.before p nonneg mh).trans small) measureReal_nonneg)
  have both := hit.trans ((measureReal_mono split (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add old
      (transfer_word p v (w.reach_meas (mg.diff mh)) nn keep))))
  linarith only [both]

end Window

end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Select a vertex by the independent-exterior visit probability
of that vertex alone. No matching or probability bins are needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
namespace Window
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}
variable {M : ℝ} (w : Window A n M) {G H : Set (Path A)} {D σ : ℝ}

def vertex (G : Set (Path A)) (D σ : ℝ) :=
  {x | conditionalTail p (base p) D (block 0 n x) ≤ σ ∧
       3 * σ ≤ w.chance p G (block 0 n x)}

omit [MeasurableSingletonClass A] [Fintype A] in
theorem vertex_reads : reads n (w.vertex p G D σ) := by
  intro x y eq
  simp only [vertex,mem_setOf_eq,eq]

theorem vertex_meas : MeasurableSet (w.vertex p G D σ) := by
  apply Angles.cells_measurable (words A n)
  exact fun x hx y hy => (w.vertex_reads p y x hy).mpr hx

theorem first_hit (mg : MeasurableSet G) (mh : MeasurableSet H)
    (late : later n (w.reach H)) (nn : 0 ≤ D) (nonneg : 0 ≤ M)
    (small : M * p.law.real H ≤ σ) :
    let B := w.vertex p G D σ
    σ * p.law.real B ≤ D * M * p.law.real (w.terminal B ∩ (G \ H)) := by
  intro B
  let U := w.reach (G \ H)
  have mB : MeasurableSet B := w.vertex_meas p
  have mU : MeasurableSet U := w.reach_meas (mg.diff mh)
  have paid : σ * p.law.real B ≤ D * p.law.real (U ∩ B) := by
    let W := words A n
    rw [←W.mass_sum p.law mB,←W.mass_sum p.law (mU.inter mB),Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro C hc
    rcases (B ∩ C).eq_empty_or_nonempty with eq | ⟨x,hx,hc'⟩
    · rw [eq,measureReal_empty,mul_zero]
      exact mul_nonneg nn measureReal_nonneg
    have same := W.eq_of_mem hc hc'
    have sub : C ⊆ B := by
      rw [←same]
      exact fun y hy => (w.vertex_reads p y x hy).mpr hx
    rw [inter_assoc,inter_eq_right.mpr sub,← same]
    exact w.charge p _ mg mh late nn nonneg small hx.1 hx.2
  rw [mul_assoc]
  exact paid.trans (mul_le_mul_of_nonneg_left (w.reach_bound p mB (mg.diff mh)) nn)

end Window

end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Charge G only at the first successful trial. The smallness
condition is propagated by induction along a spacing class, so
no choice of a last trial or numerical cutoff is required. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
namespace Window
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}
variable {M : ℝ} {G : Set (Path A)} {D σ : ℝ}

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem join_later (w : Window A n M) {T : ℕ → Set (Path A)} {I : Finset ℕ}
    (each : ∀ j ∈ I, later n (w.reach (T j))) :
    later n (w.reach (⋃ j ∈ I, T j)) := by
  have eq : w.reach (⋃ j ∈ I, T j) = ⋃ j ∈ I, w.reach (T j) := by
    ext x
    constructor
    · intro h
      obtain ⟨k,hk,ok,mem⟩ := mem_iUnion₂.mp h
      obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp mem
      exact mem_iUnion₂.mpr ⟨j,hj,mem_iUnion₂.mpr ⟨k,hk,ok,hit⟩⟩
    intro h
    obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp h
    obtain ⟨k,hk,ok,mem⟩ := mem_iUnion₂.mp hit
    exact mem_iUnion₂.mpr ⟨k,hk,ok,mem_iUnion₂.mpr ⟨j,hj,mem⟩⟩
  rw [eq]
  intro x y agree
  simp only [mem_iUnion]
  exact exists_congr fun j => exists_congr fun hj => each j hj x y agree

variable (w : ℕ → Window A n M)

def spaced (p : Process A) (w : ℕ → Window A n M)
    (G : Set (Path A)) (D σ : ℝ) (I : Finset ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j →
    later n ((w j).reach ((w i).terminal ((w i).vertex p G D σ)))

theorem class_bound (mg : MeasurableSet G) (nn : 0 ≤ D) (positive : 0 < σ)
    (nonneg : 0 ≤ M) (small : M*M*(D*M*p.law.real G) ≤ σ*σ)
    (I : Finset ℕ) (gap : spaced p w G D σ I) :
    σ * ∑ i ∈ I, p.law.real ((w i).vertex p G D σ) ≤
      D*M*p.law.real ((⋃ i ∈ I, (w i).terminal ((w i).vertex p G D σ)) ∩ G) := by
  let B := fun i => (w i).vertex p G D σ
  let T := fun i => (w i).terminal (B i)
  have mB (i) : MeasurableSet (B i) := (w i).vertex_meas p
  have mT (i) : MeasurableSet (T i) := (w i).terminal_meas (mB i)
  have d := mul_nonneg nn nonneg
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert j I last ih =>
    have keep := Finset.subset_insert j I
    have prior := ih (fun a ha b hb => gap a (keep ha) b (keep hb))
    let H := ⋃ i ∈ I, T i
    have mh : MeasurableSet H :=
      MeasurableSet.biUnion I.countable_toSet fun i _ => mT i
    have late : later n ((w j).reach H) := join_later (w j)
      (fun i hi => gap i (keep hi) j (Finset.mem_insert_self _ _) (last i hi))
    have bound : p.law.real H ≤ M * ∑ i ∈ I, p.law.real (B i) := by
      rw [Finset.mul_sum]
      exact (measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun i _ => (w i).terminal_bound p (mB i))
    have reserve : M*p.law.real H ≤ σ := by
      apply le_of_mul_le_mul_left _ positive
      calc
        _ ≤ σ*(M*(M*∑ i ∈ I, p.law.real (B i))) := by gcongr
        _ = M*M*(σ*∑ i ∈ I, p.law.real (B i)) := by ring
        _ ≤ M*M*(D*M*p.law.real G) :=
          mul_le_mul_of_nonneg_left (prior.trans
            (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) d))
              (mul_nonneg nonneg nonneg)
        _ ≤ _ := small
    have hit := (w j).first_hit p mg mh late nn nonneg reserve
    have miss := fun h : j ∈ I => lt_irrefl _ (last j h)
    rw [Finset.sum_insert miss,Finset.set_biUnion_insert,mul_add]
    have dis : Disjoint (T j ∩ (G \ H)) (H ∩ G) :=
      Set.disjoint_left.mpr fun _ ha hb => ha.2.2 hb.1
    have eq : (T j ∪ H) ∩ G = (T j ∩ (G \ H)) ∪ (H ∩ G) := by tauto_set
    change _ ≤ D*M*p.law.real ((T j ∪ H) ∩ G)
    rw [eq,measureReal_union dis (mh.inter mg),mul_add]
    exact add_le_add hit prior

end Window

end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Divide the annuli into linearly many spacing classes. Only
the clock range, the target length and the mass of the single
terminal event enter the resulting bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

def width := ⌈r.hi⌉₊ + 1

theorem same_gap {i j n : ℕ} (u : ℝ) (lt : i < j)
    (eq : i % (width r*(n+1)) = j % (width r*(n+1))) :
    u + 2*i + r.hi*(n+1:ℝ) < u + 2*j := by
  let b := width r*(n+1)
  have apart : i+b ≤ j := by
    have a := Nat.mod_add_div i b
    have c := Nat.mod_add_div j b
    change i % b = j % b at eq
    have d : i / b < j / b := by
      by_contra! no
      have := Nat.mul_le_mul_left b no
      omega
    have step := Nat.mul_le_mul_left b d
    rw [Nat.mul_succ] at step
    omega
  have pos : 0 < (n+1:ℝ) := by positivity
  have big : r.hi < width r := (Nat.le_ceil _).trans_lt (by
    rw [width,Nat.cast_add,Nat.cast_one]
    linarith)
  have next : (i:ℝ) + width r*(n+1:ℝ) ≤ j := by exact_mod_cast apart
  have more := mul_lt_mul_of_pos_right big pos
  have high := r.positive.trans_le r.ordered
  linarith only [more,next,mul_pos high pos]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

def sequence (n : ℕ) (u : ℝ) (i : ℕ) := window r n (u+2*i)

def covers (n : ℕ) (u : ℝ) (G : Set (Path A)) (D σ : ℝ) (i : ℕ) :=
  (sequence r n u i).vertex p G D σ

theorem vertex_events (n : ℕ) (u : ℝ) (G : Set (Path A)) (D σ : ℝ) :
    ∀ i, reads n (covers r p n u G D σ i) :=
  fun i => (sequence r n u i).vertex_reads p

theorem expense (n : ℕ) (u : ℝ) {G : Set (Path A)} {D σ : ℝ} (mg : MeasurableSet G)
    (nn : 0 ≤ D) (positive : 0 < σ)
    (small : multiplicity r * multiplicity r * (D * multiplicity r * p.law.real G) ≤ σ*σ) :
    Annulus.expense p.law (covers r p n u G D σ)
      (width r * (n+1:ℝ) * (D * multiplicity r * p.law.real G / σ)) := by
  intro d
  let b := width r * (n+1)
  let w := sequence r n u
  let f i := p.law.real (covers r p n u G D σ i)
  let I a := (Finset.range d).filter (fun i => i % b = a)
  have cls (a : ℕ) : (∑ i ∈ I a, f i) ≤ D * multiplicity r * p.law.real G / σ := by
    have late : Window.spaced p w G D σ (I a) := by
      intro i hi j hj lt
      have eq := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
      exact old_later r (same_gap r u lt eq) ((w i).vertex_reads p)
    rw [le_div_iff₀ positive,mul_comm]
    exact (Window.class_bound p w mg nn positive (mult_pos r).le small _ late).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right)
        (mul_nonneg nn (mult_pos r).le))
  have pos : 0 < b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have maps : ∀ i ∈ Finset.range d, i % b ∈ Finset.range b :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt i pos)
  rw [←Finset.sum_fiberwise_of_maps_to maps f]
  have h := Finset.sum_le_sum (s := Finset.range b) (fun a _ => cls a)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,b,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! A common exterior experiment gives a vertex cover. Every
geometric pair must send at least one endpoint into G on a
fixed positive fraction of the common exteriors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}
variable {M D σ : ℝ} {G : Set (Path A)} {w : Window A n M}

def strikes (w : Window A n M) (G : Set (Path A)) (σ : ℝ) (v z : Word A n) :=
  ∃ E : Set (Path A × Future A), 6 * σ ≤ (p.law.prod (base p)).real E ∧
    ∀ t ∈ E, pin v t ∈ w.reach G ∨ pin z t ∈ w.reach G

omit [MeasurableSingletonClass A] [Fintype A] in
theorem strikes.hit {v z : Word A n} (h : strikes p w G σ v z) :
    3 * σ ≤ w.chance p G v ∨ 3 * σ ≤ w.chance p G z := by
  obtain ⟨E,mass,hit⟩ := h
  have sub : E ⊆ (pin v ⁻¹' w.reach G) ∪ (pin z ⁻¹' w.reach G) := fun x hx => hit x hx
  have pair : 6 * σ ≤ w.chance p G v + w.chance p G z :=
    mass.trans ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  by_contra! small
  linarith only [pair,small.1,small.2]

omit [MeasurableSingletonClass A] [Fintype A] in
theorem via_future {v z : Word A n} {E : Set (Path A)} (mass : 6*σ ≤ p.law.real E)
    (send : ∀ y ∈ E, ∀ x, pin v (x,future y) ∈ w.reach G ∨
      pin z (x,future y) ∈ w.reach G) (mg : MeasurableSet G) :
    strikes p w G σ v z := by
  let T := (pin v ⁻¹' w.reach G) ∪ (pin z ⁻¹' w.reach G)
  have mt : MeasurableSet T :=
    ((pin_meas v) (w.reach_meas mg)).union ((pin_meas z) (w.reach_meas mg))
  have sub : univ ×ˢ E ⊆ (Prod.map id future) ⁻¹' T := fun x hx => send _ hx.2 _
  refine ⟨T,?_,fun _ h => h⟩
  have bound := measureReal_mono (μ := p.law.prod p.law) sub (measure_ne_top _ _)
  rw [measureReal_prod_prod,probReal_univ,one_mul,measureReal_def (μ := p.law.prod p.law),
    ←Measure.map_apply (measurable_id.prodMap measurable_future) mt,
    ←Measure.map_prod_map _ _ measurable_id measurable_future,Measure.map_id] at bound
  exact mass.trans bound

def safe (μ : Measure (Path A)) (n : ℕ) (D σ : ℝ) :=
  ∀ x, 0 < μ.real ((words A n).atPoint x) →
    conditionalTail p (base p) D (block 0 n x) ≤ σ

variable {K J T : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

theorem screen {μ : Measure (Path A)} {u : ℝ} {offset : ℕ} {R : Cells (Path A)}
    {Y : J → Path A → ℝ} {X : T → Path A → ℝ} (retained : safe p μ n D σ)
    (probe : ∀ i x, ∀ y ∈ R.atPoint x, Weave.close Y X (offset+i) x y →
      ¬Weave.close Y X (offset+i+1) x y →
        strikes p (sequence r n u i) G σ (block 0 n x) (block 0 n y)) :
    Annulus.retained μ (words A n) R Y X offset (covers r p n u G D σ) := by
  intro i x y hy hx1 hy1 near far
  exact ((probe i x y hy near far).hit p).imp
    (fun h => ⟨retained x hx1,h⟩) (fun h => ⟨retained y hy1,h⟩)


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! One choice of threshold controls all target lengths for
any prescribed loss of words. The same retained set works for
every subsequent geometric scale and every terminal event. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A) {n : ℕ}

def guard (D σ : ℝ) (n : ℕ) :=
  {x | conditionalTail p (base p) D (block 0 n x) ≤ σ}

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem guard_reads (D σ : ℝ) : reads n (guard p D σ n) := by
  intro x y h
  simp only [guard,mem_setOf_eq,h]

omit [Nonempty A] in
theorem guard_meas (D σ : ℝ) (n : ℕ) : MeasurableSet (guard p D σ n) :=
  Angles.cells_measurable (words A n) fun x hx y hy =>
    (guard_reads p D σ y x hy).mpr hx

omit [Nonempty A] in
theorem retain {σ η : ℝ} (pos : 0 < σ) (cheap : 0 < η) :
    ∃ D : ℝ, 1 < D ∧ ∀ n : ℕ, p.law.real (guard p D σ n)ᶜ ≤ η := by
  let ν := fun _ : Unit => base p
  have ac : FamilyAC (base p) ν := fun ε h => ⟨ε,h,fun _ _ _ e => e⟩
  obtain ⟨q⟩ := two_ends ac pos (half_pos cheap)
  refine ⟨q.D,q.large,?_⟩
  intro n
  have sub : (guard p q.D σ n)ᶜ ⊆ q.minus ∪ shift n ⁻¹' q.plus :=
    fun x hx => q.cover n () (show σ < conditionalTail p (base p) q.D (block 0 n x)
      from lt_of_not_ge hx)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [p.shift_measure q.mplus]
  exact (add_le_add q.small_minus q.small_plus).trans_eq (add_halves η)

omit [Nonempty A] in
theorem safe_of_guard {D σ : ℝ} {μ : Measure (Path A)} (none : μ (guard p D σ n)ᶜ = 0) :
    safe p μ n D σ := by
  intro x hx
  by_contra no
  have sub : (words A n).atPoint x ⊆ (guard p D σ n)ᶜ :=
    fun y hy e => no ((guard_reads p D σ y x hy).mp e)
  rw [measureReal_def,measure_mono_null sub none,ENNReal.toReal_zero] at hx
  exact lt_irrefl _ hx


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! A small enough terminal event pays the prescribed linear
charge, including for an experiment dominated by the true law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

theorem barrier {D C σ δ : ℝ} (hd : 0 < D) (hc : 0 < C) (hs : 0 < σ) (hd' : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ g : ℝ, g ≤ γ →
      multiplicity r * multiplicity r * (D * multiplicity r * g) ≤ σ*σ ∧
      ∀ n : ℕ, 0 < n →
        C * (width r * (n+1:ℝ) * (D * multiplicity r * g / σ)) ≤ δ*n := by
  let M := multiplicity r
  let W : ℝ := width r
  have hm : 0 < M := mult_pos r
  have hw : 0 < W := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨min (σ*σ/(M*M*(D*M))) (δ*σ/(2*C*W*D*M)),by positivity,?_⟩
  intro g bound
  obtain ⟨a,b⟩ := le_min_iff.mp bound
  have small := (le_div_iff₀ (by positivity : 0 < M*M*(D*M))).mp a
  have cap := (le_div_iff₀ (by positivity : 0 < 2*C*W*D*M)).mp b
  refine ⟨?_,?_⟩
  · change M*M*(D*M*g) ≤ _
    convert small using 1
    ring
  intro n hn
  change C * (W * _ * (D * M * g / σ)) ≤ _
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hs]
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right cap
    (show 0 ≤ (n+1:ℝ) by positivity),mul_le_mul_of_nonneg_left nn (mul_pos hd' hs).le]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

theorem budget {D C σ δ : ℝ} (hd : 0 < D) (hc : 0 < C) (hs : 0 < σ) (hd' : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 0 < n →
      ∀ μ : Measure (Path A), Dominates p.law μ C →
      ∀ G : Set (Path A), MeasurableSet G → p.law.real G ≤ γ → ∀ u : ℝ,
        Annulus.expense μ (covers r p n u G D σ) (δ*n) := by
  obtain ⟨γ,pos,limit⟩ := barrier r hd hc hs hd'
  refine ⟨γ,pos,?_⟩
  intro n hn μ dom G mg mass u d
  obtain ⟨small,room⟩ := limit _ mass
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (expense r p n u mg hd.le hs small d)
    hc.le).trans (room n hn))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => dom _ ((sequence r n u i).vertex_meas p)


end Reverse
end CutOverlaps.Dictionary.MetricCode
end

/-! Reverse covering reduced to a single exceptional terminal
event and a uniformly positive family of common future probes.
The retained word guard is fixed before the charge tolerance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Cells Grid
namespace Reverse
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J T : Type*}

def detected (n offset : ℕ) (R : Cells (Path A)) (Y : J → Path A → ℝ)
    (X : T → Path A → ℝ) (σ γ : ℝ) :=
  ∃ (u : ℝ) (G : Set (Path A)), MeasurableSet G ∧ p.law.real G ≤ γ ∧
    ∀ i x, ∀ y ∈ R.atPoint x, Weave.close Y X (offset+i) x y →
      ¬Weave.close Y X (offset+i+1) x y →
        ∃ E : Set (Path A), 6*σ ≤ p.law.real E ∧
          ∀ z ∈ E, ∀ a, pin (block 0 n x) (a,future z) ∈ (sequence r n u i).reach G ∨
            pin (block 0 n y) (a,future z) ∈ (sequence r n u i).reach G

theorem reverse_cover {σ η : ℝ} (hs : 0 < σ) (cheap : 0 < η) :
    ∃ D : ℝ, 1 < D ∧ (∀ n : ℕ, p.law.real (guard p D σ n)ᶜ ≤ η) ∧
    ∀ C : ℝ, 0 < C → ∀ δ : ℝ, 0 < δ →
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 0 < n →
    ∀ μ : Measure (Path A), Dominates p.law μ C → μ (guard p D σ n)ᶜ = 0 →
    ∀ (offset : ℕ) (R : Cells (Path A)) (Y : J → Path A → ℝ) (X : T → Path A → ℝ),
    detected r p n offset R Y X σ γ →
    ∃ B, Annulus.events (words A n) B ∧ Annulus.retained μ (words A n) R Y X offset B ∧
      Annulus.expense μ B (δ*n) := by
  obtain ⟨D,large,discard⟩ := retain p hs cheap
  refine ⟨D,large,discard,?_⟩
  intro C hc δ hd
  obtain ⟨γ,pos,due⟩ := budget r p (zero_lt_one.trans large) hc hs hd
  refine ⟨γ,pos,?_⟩
  rintro n hn μ dom safeμ offset R Y X ⟨u,G,mg,small,handle⟩
  refine ⟨covers r p n u G D σ,?_,?_,due n hn μ dom G mg small u⟩
  · exact fun i x y eq => vertex_events r p _ _ _ _ _ i y x eq
  apply screen p r (safe_of_guard p safeμ)
  intro i x y hy near far
  obtain ⟨E,mass,send⟩ := handle i x y hy near far
  exact via_future p mass send mg


end Reverse
end CutOverlaps.Dictionary.MetricCode
end
