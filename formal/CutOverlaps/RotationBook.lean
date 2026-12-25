import CutOverlaps.RotationTube

/-! Heavy children of a physical coarse cell. The acceptance region
in the ambient space is open, even when the set of coding paths
is uncountable. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}

def box (T : Finset (Axis K)) (j : ℕ) := (readings r norm T).cell 0 j

def table (T : Finset (Axis K)) (j n : ℕ) (t : ℝ) :=
  Angles.heavy p.law (box r norm T (j+n)) (box r norm T j) t

def hits (T : Finset (Axis K)) (j n : ℕ) (t : ℝ) (w : ℕ) :=
  {z : Space K | ∃ x ∈ table r norm p T j n t,
    dist z (Natural.code r norm x) < w * period (j+n)}

theorem open_hits (T : Finset (Axis K)) (j n : ℕ) (t : ℝ) (w : ℕ) :
    IsOpen (hits r norm p T j n t w) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨x,hx,close⟩
  exact ⟨Metric.ball (Natural.code r norm x) (w * period (j+n)),
    fun _ hv => ⟨x,hx,hv⟩,Metric.isOpen_ball,close⟩

theorem smaller (j n : ℕ) : period (j+n) ≤ period j :=
  tolerance_anti (Nat.cast_le.mpr (Nat.le_add_right j n))

include h in
theorem both (j w : ℕ) (z : Space K) {x y : Path A}
    (a : dist z (Natural.code r norm x) ≤ w*period j)
    (b : dist z (Natural.code r norm y) ≤ w*period j) :
    (readings r norm T).within x y (↑(w+w)*period j) := by
  intro i
  apply ((MetricCode.view r norm h).upper x y i).trans
  refine (dist_triangle_left _ _ z).trans ?_
  rw [Nat.cast_add,add_mul]
  exact add_le_add a b


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! A list of centers covering every heavy child near a prescribed
point. The number of centers depends only on the threshold, radius
and fixed atlas. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}

def count (T : Finset (Axis K)) (w : ℕ) : ℝ := Angles.boxes ↥T (w+w)

theorem count_nn (T : Finset (Axis K)) (w : ℕ) : 0 ≤ count T w := Nat.cast_nonneg _

include h

theorem centers (j n w : ℕ) (t : ℝ) (z : Space K) :
    ∃ S : Finset (Space K), S.card * tolerance t ≤ count T w ∧
      ∀ x ∈ table r norm p T j n t, dist z (Natural.code r norm x) ≤ w*period j →
        ∃ a ∈ S, dist a (Natural.code r norm x) ≤ 2*period (j+n) := by
  by_cases near : ∃ y, dist z (Natural.code r norm y) ≤ w*period j
  · obtain ⟨y,hy⟩ := near
    obtain ⟨L,few,cover⟩ := Angles.heavy_near p (readings r norm T) j n (w+w) y t
    let X := box r norm T (j+n)
    have choose (B : Set (Path A)) : ∃ u, B ∈ X.parts → X.atPoint u = B := by
      by_cases hb : B ∈ X.parts
      · obtain ⟨x,rfl⟩ := X.represented hb
        exact ⟨x,fun _ => rfl⟩
      exact ⟨y,fun a => (hb a).elim⟩
    choose f hf using choose
    let g (B : Set (Path A)) := Natural.code r norm (f B)
    refine ⟨L.image g, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
      (tolerance_pos _).le).trans few,?_⟩
    intro x hx a
    have hl := cover x hx (both r norm h j w z hy a)
    refine ⟨_,Finset.mem_image_of_mem g hl,width_atlas r norm h (θ:=0) ?_⟩
    change x ∈ X.atPoint (f (X.atPoint x))
    rw [hf _ (X.finite.mem_toFinset.mpr (mem_range_self x))]
    exact X.mem x
  exact ⟨∅,by simp only [Finset.card_empty,Nat.cast_zero,zero_mul]; exact count_nn T w,
    fun x _ close => (near ⟨x,close⟩).elim⟩


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! Bounds on every atom of a partition can be added before
summing over the centers. These inequalities apply to outer mass. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E G : Set Ω} {t u C R : ℝ}

theorem rows (P : Cells Ω) (cost : ∀ H ∈ P.parts, μ.real (H ∩ E) ≤ R * μ.real H) :
    μ.real E ≤ R := by
  have sub : E ⊆ ⋃ H ∈ P.parts, H ∩ E := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨_,P.finite.mem_toFinset.mpr (mem_range_self x),P.mem x,hx⟩
  refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le P.parts _).trans
    ((Finset.sum_le_sum cost).trans_eq ?_))
  have h := P.mass_sum μ MeasurableSet.univ
  simp only [univ_inter,probReal_univ] at h
  rw [←Finset.mul_sum,h,mul_one]

theorem listed (S : Finset J) (f : J → Set Ω) (few : S.card * tolerance t ≤ C) (nn : 0 ≤ R)
    (cover : ∀ x ∈ E, ∃ a ∈ S, x ∈ f a)
    (pay : ∀ a ∈ S, μ.real (G ∩ f a) ≤ tolerance u * R) :
    μ.real (G ∩ E) ≤ C * tolerance (u-t) * R := by
  have sub : G ∩ E ⊆ ⋃ a ∈ S, G ∩ f a := by
    rintro x ⟨hx,h⟩
    obtain ⟨a,ha,ok⟩ := cover x h
    exact mem_iUnion₂.mpr ⟨a,ha,hx,ok⟩
  refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le S _).trans
    ((Finset.sum_le_card_nsmul _ _ _ pay).trans ?_))
  rw [nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ nn
  have eq : tolerance t * tolerance (u-t) = tolerance u := by
    rw [←Grid.tolerance_add,add_sub_cancel]
  have le := mul_le_mul_of_nonneg_right few (tolerance_pos (u-t)).le
  rwa [mul_assoc,eq] at le

theorem exceptions (H : Set Ω) :
    μ.real E ≤ μ.real Gᶜ + μ.real (G ∩ H) + μ.real (E ∩ Hᶜ) := by
  have sub : E ⊆ Gᶜ ∪ (G ∩ H) ∪ (E ∩ Hᶜ) := by
    intro x hx
    by_cases hg : x ∈ G
    · by_cases hh : x ∈ H
      · exact Or.inl (Or.inr ⟨hg,hh⟩)
      exact Or.inr ⟨hx,hh⟩
    exact Or.inl (Or.inl hg)
  exact (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! Simple scale estimates for stopping on a fixed stride. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows

theorem decay {a : ℝ} (pos : 0 < a) (B : ℝ) :
    Tendsto (fun n : ℕ => B * tolerance (a*n)) atTop (𝓝 0) := by
  have below : tolerance a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos pos)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (tolerance_pos a).le below).const_mul B
  simpa only [mul_zero,mul_comm a,Angles.tolerance_power] using h

theorem absorbs {ε : ℝ} (pe : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ ε*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/ε))] with n le
  rw [mul_comm]
  exact (div_le_iff₀ pe).mp le

theorem rounded {b : ℕ} (pb : 0 < b) {ε D : ℝ} (pe : 0 < ε) (nn : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, 0 < n/b ∧ n ≤ 2*(b*(n/b)) ∧
      ε*n ≤ (D-3*ε)*↑(b*(n/b)) - (D-5*ε)*n := by
  filter_upwards [absorbs pe (D*b),eventually_ge_atTop b] with n pay big
  have q : 0 < n/b := Nat.div_pos big pb
  have hm := Nat.mod_lt n pb
  have he := Nat.mod_add_div n b
  have hb : b ≤ b*(n/b) := Nat.le_mul_of_pos_right b q
  have hn : (n:ℝ) ≤ ↑(b*(n/b)) + b := by exact_mod_cast (show n ≤ b*(n/b)+b by omega)
  have le : (↑(b*(n/b)):ℝ) ≤ n := Nat.cast_le.mpr (Nat.mul_div_le n b)
  refine ⟨q,by omega,?_⟩
  linarith only [pay,mul_le_mul_of_nonneg_left hn nn,mul_le_mul_of_nonneg_left le pe.le]


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! One finite covering list for a neighborhood of the heavy
children, valid for all centers in a coarse ball. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}
include h

theorem cover (j n w R : ℕ) (t : ℝ) (z : Space K) :
    ∃ S : Finset (Space K), S.card * tolerance t ≤ count T (R+w) ∧
      ∀ v ∈ hits r norm p T j n t w, dist z v ≤ R*period j →
        ∃ a ∈ S, dist a v ≤ (↑(w+2))*period (j+n) := by
  obtain ⟨S,few,ok⟩ := centers r norm p h j n (R+w) t z
  refine ⟨S,few,?_⟩
  rintro v ⟨x,hx,near⟩ hv
  have le : dist z (Natural.code r norm x) ≤ ↑(R+w)*period j := by
    rw [Nat.cast_add,add_mul]
    exact (dist_triangle _ v _).trans (add_le_add hv (near.le.trans
      (mul_le_mul_of_nonneg_left (smaller j n) (Nat.cast_nonneg _))))
  obtain ⟨a,ha,low⟩ := ok x hx le
  refine ⟨a,ha,(dist_triangle _ (Natural.code r norm x) _).trans ?_⟩
  rw [Nat.cast_add,Nat.cast_ofNat,add_comm (w:ℝ),add_mul,dist_comm (Natural.code r norm x)]
  exact add_le_add low near.le

theorem close_cells (j w : ℕ) (z : Space K) :
    ∃ S : Finset (Set (Path A)), S.card ≤ Angles.boxes ↥T (w+w) ∧
      ∀ x, dist z (Natural.code r norm x) ≤ w*period j →
        (box r norm T j).atPoint x ∈ S := by
  by_cases near : ∃ y, dist z (Natural.code r norm y) ≤ w*period j
  · obtain ⟨y,hy⟩ := near
    obtain ⟨L,few,_,ok⟩ := Angles.spatial_cells (readings r norm T) j (w+w) y
    exact ⟨L,few,fun x hx => ok x (both r norm h j w z hy hx)⟩
  exact ⟨∅,by simp,fun x hx => (near ⟨x,hx⟩).elim⟩


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! Two simultaneous light-cell thresholds in the entropy integral.
The lower threshold is allowed to be negative. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t u : ℝ}
open Angles

theorem bands (X Y : Cells Ω) (le : t ≤ u) :
    μ.real (Angles.heavy μ X Y t)ᶜ * t + μ.real (Angles.heavy μ X Y u)ᶜ * (u-t) ≤
      entropy μ univ X Y := by
  let S := (Angles.heavy μ X Y t)ᶜ
  let T := (Angles.heavy μ X Y u)ᶜ
  have ms : MeasurableSet S := (heavy_measurable _ _ _ _).compl
  have mt : MeasurableSet T := (heavy_measurable _ _ _ _).compl
  have low : S.indicator (fun _ => t) + T.indicator (fun _ => u-t) ≤ᵐ[μ] score μ univ X Y := by
    filter_upwards [live_ae μ (Y.pair X)] with x hx
    simp only [Pi.add_apply,score,pointCost,univ_inter]
    have a : μ.real ((Y.pair X).atPoint x) ≤ μ.real (Y.atPoint x) :=
      measureReal_mono inter_subset_left
    have enough (v) (hv : x ∈ (Angles.heavy μ X Y v)ᶜ) :
        v ≤ bits (μ.real ((Y.pair X).atPoint x)) - bits (μ.real (Y.atPoint x)) := by
      rw [le_sub_iff_add_le,←bits_shift _ (hx.trans_le a)]
      exact bits_mono hx (not_lt.mp hv)
    by_cases hu : x ∈ T
    · have hs : x ∈ S := fun h => hu ((mul_le_mul_of_nonneg_right (tolerance_anti le)
        (measureReal_nonneg (μ:=μ) (s:=Y.atPoint x))).trans_lt h)
      rw [indicator_of_mem hu,indicator_of_mem hs,add_sub_cancel]
      exact enough _ hu
    rw [indicator_of_notMem hu,add_zero]
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]
      exact enough _ hs
    rw [indicator_of_notMem hs]
    exact sub_nonneg.mpr (bits_mono hx a)
  have cost := integral_mono_ae (((integrable_const _).indicator ms).add
    ((integrable_const _).indicator mt)) (score_integrable μ univ X Y) low
  simp only [Pi.add_apply] at cost
  rw [integral_add ((integrable_const _).indicator ms) ((integrable_const _).indicator mt),
    integral_indicator ms,integral_indicator mt,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul] at cost
  rwa [entropy,setIntegral_univ]


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! A stopping prefix has a common center. Bound the probability
of belonging to a short list of heavy children using the ambient
small-ball estimate at any earlier depth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}
variable {H E : Set (Path A)}

omit [Nonempty A] in
theorem root_center (hb : H ∈ (PrefixReport.report r j).parts) :
    ∃ z : Space K, ∀ x ∈ H, dist z (Natural.code r norm x) ≤ period j := by
  obtain ⟨y,rfl⟩ := (PrefixReport.report r j).represented hb
  refine ⟨Tube.value r c (ambient K) j y,fun x hx => ?_⟩
  rw [←Tube.stable r (ambient K) hx,Tube.value,ambient_eq,dist_comm]
  exact Probe.radius r norm (PrefixReport.hit r j x).1

def price (T : Finset (Axis K)) := count T 1 * Natural.options K 4

theorem price_nn (T : Finset (Axis K)) : 0 ≤ price T :=
  mul_nonneg (count_nn T 1) (Nat.cast_nonneg _)

include h in
theorem prefix_cost (hb : H ∈ (PrefixReport.report r j).parts) (le : m ≤ n)
    (small : ∀ z : Space K, p.law.real ((H ∩ Eᶜ) ∩
      {x | dist z (Natural.code r norm x) ≤ 2*period (j+m)}) ≤
        Natural.options K 4 * (tolerance u * p.law.real H)) :
    p.law.real (H ∩ (table r norm p T j n t ∩ Eᶜ)) ≤
      price T * tolerance (u-t) * p.law.real H := by
  obtain ⟨z,hz⟩ := root_center r norm hb
  obtain ⟨S,few,ok⟩ := centers r norm p h j n 1 t z
  let f (a : Space K) := {x | dist a (Natural.code r norm x) ≤ 2*period (j+m)}
  have cover (x) (hx : x ∈ H ∩ table r norm p T j n t) : ∃ a ∈ S, x ∈ f a := by
    obtain ⟨a,ha,near⟩ := ok x hx.2 (by simpa only [Nat.cast_one,one_mul] using hz x hx.1)
    exact ⟨a,ha,near.trans (mul_le_mul_of_nonneg_left
      (tolerance_anti (Nat.cast_le.mpr (Nat.add_le_add_left le j))) (by norm_num))⟩
  have pay (a) (_ : a ∈ S) : p.law.real ((H ∩ Eᶜ) ∩ f a) ≤
      tolerance u * (Natural.options K 4 * p.law.real H) := by
    rw [mul_left_comm]
    exact small a
  have sub : H ∩ (table r norm p T j n t ∩ Eᶜ) ⊆
      (H ∩ Eᶜ) ∩ (H ∩ table r norm p T j n t) :=
    fun _ hx => ⟨⟨hx.1,hx.2.2⟩,hx.1,hx.2.1⟩
  refine (measureReal_mono sub).trans ((listed p.law S f few
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) cover pay).trans_eq ?_)
  unfold price
  ring


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! Off-diagonal estimate. A translated point which hits the short
list, while absent from the longer list, has exponentially small
probability in the gap of the two thresholds. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}

def shifted (T : Finset (Axis K)) (j n : ℕ) (t : ℝ) (w : ℕ) (v : Space K) :=
  {x | Natural.code r norm x + v ∈ hits r norm p T j n t w}

theorem measurable_shifted (T : Finset (Axis K)) (j n : ℕ) (t : ℝ) (w : ℕ) (v : Space K) :
    MeasurableSet (shifted r norm p T j n t w v) := by
  have f : Measurable (fun x => Natural.code r norm x + v) :=
    (Natural.measurable r norm).add measurable_const
  exact f (open_hits r norm p T j n t w).measurableSet

theorem undo (a x v : Space K) : dist (a-v) x = dist a (x+v) := by
  rw [←dist_add_right (a-v) x v,sub_add_cancel]

def off_cost (T : Finset (Axis K)) (w : ℕ) := count T (2+w) * count T (w+2)

include h

theorem light_ball {H : Set (Path A)} (hb : H ∈ (box r norm T j).parts)
    (n w : ℕ) (u : ℝ) (a : Space K) :
    p.law.real ((H ∩ (table r norm p T j n u)ᶜ) ∩
      {x | dist a (Natural.code r norm x) ≤ w*period (j+n)}) ≤
        tolerance u * (count T w * p.law.real H) := by
  obtain ⟨S,few,ok⟩ := close_cells r norm h (j+n) w a
  rw [mul_left_comm]
  exact Tube.small_list p.law _ (mul_nonneg (tolerance_pos _).le measureReal_nonneg)
    (Excision.light_mass p.law hb (box r norm T (j+n))) few ok

theorem off (j n w : ℕ) (t u : ℝ) (v : Space K) :
    p.law.real ((table r norm p T j n u)ᶜ ∩ shifted r norm p T j n t w v) ≤
      off_cost T w * tolerance (u-t) := by
  refine rows p.law (box r norm T j) ?_
  intro H hb
  obtain ⟨x,hx⟩ := (box r norm T j).represented hb
  obtain ⟨S,few,ok⟩ := cover r norm p h j n w 2 t (Natural.code r norm x + v)
  let B := shifted r norm p T j n t w v
  let f (a : Space K) := {y | dist (a-v) (Natural.code r norm y) ≤ ↑(w+2)*period (j+n)}
  have see (y) (hy : y ∈ H ∩ B) : ∃ a ∈ S, y ∈ f a := by
    have near : dist (Natural.code r norm x + v) (Natural.code r norm y + v) ≤
        ↑(2:ℕ)*period j := by
      rw [dist_add_right,Nat.cast_ofNat]
      exact width_atlas r norm h (θ:=0) (show y ∈ (box r norm T j).atPoint x from
        by rw [hx]; exact hy.1)
    obtain ⟨a,ha,le⟩ := ok _ hy.2 near
    exact ⟨a,ha,by unfold f; rw [mem_setOf_eq,undo]; exact le⟩
  have pay (a) (_ : a ∈ S) := light_ball r norm p h hb n (w+2) u (a-v)
  let E := (table r norm p T j n u)ᶜ
  have sub : H ∩ (E ∩ B) ⊆ (H ∩ E) ∩ (H ∩ B) :=
    fun _ hy => ⟨⟨hy.1,hy.2.1⟩,hy.1,hy.2.2⟩
  refine (measureReal_mono sub).trans ((listed p.law S f few
    (mul_nonneg (count_nn _ _) measureReal_nonneg) see pay).trans_eq ?_)
  unfold off_cost
  ring


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform lower tail of surprise for true codings. The cut may
start arbitrarily late, including at the empty word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}

include h in
theorem tail {D δ ε γ : ℝ} (nn : 0 ≤ D) (input : Tube.Uniform r norm p D δ)
    (pe : 0 < ε) (pg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      p.law.real (table r norm p T j n ((D-5*ε)*n)) ≤ γ := by
  have pos : 0 < γ/3 := by positivity
  obtain ⟨b,pb,a,pa,cut⟩ := input ε pe _ pos
  filter_upwards [rounded pb pe nn,(decay (half_pos pa) 1).eventually_lt_const pos,
    (decay pe (price T)).eventually_lt_const pos] with n scale exp₁ exp₂ j
  let m := b*(n/b)
  let t := (D-5*ε)*n
  let u := (D-3*ε)*m
  obtain ⟨G,_,good,hg⟩ := cut _ scale.1 j
  obtain ⟨E,_,each⟩ := hg (ambient K)
  have rare : p.law.real (G ∩ E) ≤ γ/3 := by
    have le : (n:ℝ) ≤ 2*m := by exact_mod_cast scale.2.1
    have ea : a/2*n ≤ a*m := by linarith only [mul_le_mul_of_nonneg_left le pa.le]
    have small := rows p.law (E:=G ∩ E) (PrefixReport.report r j) (R:=tolerance (a*m))
      (fun H hb => by rw [←inter_assoc]; exact (each H hb).1)
    rw [one_mul] at exp₁
    exact small.trans ((tolerance_anti ea).trans exp₁.le)
  have heavy : p.law.real (table r norm p T j n t ∩ Eᶜ) ≤ γ/3 := by
    refine (rows p.law (PrefixReport.report r j) (R:=price T * tolerance (u-t)) ?_).trans
      ((mul_le_mul_of_nonneg_left (tolerance_anti scale.2.2) (price_nn T)).trans exp₂.le)
    intro H hb
    apply prefix_cost r norm p h hb (Nat.mul_div_le n b)
    intro z
    have low := (each H hb).2 2 z
    simpa only [slope_ambient,Past.observed,ambient_eq,Nat.cast_ofNat] using low
  refine (exceptions p.law (G:=G) E).trans ?_
  change p.law.real Gᶜ + p.law.real (G ∩ E) +
    p.law.real (table r norm p T j n t ∩ Eᶜ) ≤ γ
  linarith only [good,rare,heavy]


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! The actual spatial point is heavy with high probability,
uniformly over all starting depths. No freedom in the final depth
or a posteriori choice of translation is used here. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}

theorem compare {a b D ε η : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (nn : 0 ≤ D)
    (pe : 0 < ε) (ph : 0 < η) (small : a ≤ ε*η/(2*(D+1)))
    (price : (1-a)*(D-5*(ε*η/12)) + b*((D+ε)-(D-5*(ε*η/12))) ≤ D + ε*η/12) :
    b ≤ η := by
  have pay := (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp small
  apply le_of_mul_le_mul_left _ pe
  linarith only [price,pay,pa,mul_nonneg pa (mul_pos pe ph).le,mul_nonneg pb (mul_pos pe ph).le]

include h in
theorem typical {δ ε η : ℝ} (input : Tube.Uniform r norm p (dim r norm p) δ)
    (pe : 0 < ε) (ph : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      p.law.real (table r norm p T j n ((dim r norm p+ε)*n))ᶜ ≤ η := by
  let D := dim r norm p
  let ξ := ε*η/12
  have pos : 0 < ξ := by unfold ξ; positivity
  have nn : 0 ≤ D := MetricCode.nn r norm p
  have small : 0 < ε*η/(2*(D+1)) := by positivity
  filter_upwards [tail r norm p h nn input pos small,Windows.upper r norm p h pos,
    eventually_gt_atTop 0] with n low high pn j
  let X := box r norm T (j+n)
  let Y := box r norm T j
  have le : (D-5*ξ)*n ≤ (D+ε)*n :=
    mul_le_mul_of_nonneg_right (by linarith only [pe,pos]) (Nat.cast_nonneg n)
  have cost := (bands p.law X Y le).trans (high j 0)
  rw [probReal_compl_eq_one_sub (Angles.heavy_measurable _ _ _ _),←sub_mul,←mul_assoc,
    ←mul_assoc,←add_mul] at cost
  exact compare measureReal_nonneg measureReal_nonneg nn pe ph (low j)
    (le_of_mul_le_mul_right cost (Nat.cast_pos.mpr pn))


end Book
end CutOverlaps.Dictionary.MetricCode
end

/-! The main estimates for the two threshold lists. The same atlas
and the same projection gap are used throughout. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Book
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} (h : detects T) {n m j w : ℕ} {t u : ℝ}

theorem of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p)) :
    ∃ T : Finset (Axis K), detects T ∧ ∃ δ : ℝ, 0 < δ ∧
      Tube.Uniform r norm p (dim r norm p) δ ∧
      (∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
        p.law.real (table r norm p T j n ((dim r norm p+ε)*n))ᶜ ≤ η) ∧
      ∀ (j n w : ℕ) (t u : ℝ) (v : Space K),
        p.law.real ((table r norm p T j n u)ᶜ ∩ shifted r norm p T j n t w v) ≤
          off_cost T w * tolerance (u-t) := by
  obtain ⟨S,hs⟩ := finite_directions K
  obtain ⟨δ,pos,full⟩ := Tube.of_strict r norm p hp gap
  exact ⟨S,hs,δ,pos,full,fun _ pe _ pg =>
    typical r norm p hs full pe pg,off r norm p hs⟩


end Book
end CutOverlaps.Dictionary.MetricCode
end
