import CutOverlaps.RotationDistribution

/-! Concatenation of independently sampled two-sided paths. The
entire nonnegative tail of the second input starts at the cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A : Type*} [MeasurableSpace A] {P Q : Measure (Path A)}

def joinAt (m : ℕ) (u : Path A × Path A) :=
  splice m (u.1,MobiusOverlaps.Cuts.shift (-(m:ℤ)) u.2)

theorem measurable_joinAt (m : ℕ) : Measurable (joinAt (A := A) m) :=
  (measurable_splice _).comp (measurable_fst.prodMk ((measurable_shift _).comp measurable_snd))

def glue (m : ℕ) (P Q : Measure (Path A)) := (P.prod Q).map (joinAt m)

instance glue_prob (m : ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (glue m P Q) :=
  Measure.isProbabilityMeasure_map (measurable_joinAt _).aemeasurable

theorem glue_joint (m : ℕ) (p : Process A) : glue m p.law p.law = joint p.law m := by
  have e : joinAt (A := A) m =
      splice m ∘ Prod.map id (MobiusOverlaps.Cuts.shift (-(m:ℤ))) := rfl
  rw [glue,e,←Measure.map_map (measurable_splice _)
    (measurable_id.prodMap (measurable_shift _)),
    ←Measure.map_prod_map _ _ measurable_id (measurable_shift _),Measure.map_id,p.stationary]
  rfl

omit [MeasurableSpace A] in
theorem front_block (m : ℕ) (x y : Path A) :
    block 0 m (joinAt m (x,y)) = block 0 m x := by
  funext i
  simp only [MobiusOverlaps.Cuts.block,joinAt,splice]
  rw [if_pos (by omega)]

omit [MeasurableSpace A] in
theorem fresh_tail (m : ℕ) (x y : Path A) (i : ℤ) (hi : 0 ≤ i) :
    MobiusOverlaps.Cuts.shift m (joinAt m (x,y)) i = y i := by
  simp only [MobiusOverlaps.Cuts.shift,joinAt,splice]
  rw [if_neg (by omega),add_neg_cancel_right]

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform comparison under finitely many independent cuts, also
for asymptotic changes of the test distribution. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A : Type*} [MeasurableSpace A] {p : Process A} {ν : ℕ → Measure (Path A)}

def controlled (p : Process A) (ν : ℕ → Measure (Path A)) :=
  ∀ η : ℝ, 0 < η → ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n in atTop, MobiusOverlaps.Cuts.Controls p.law (ν n) D η

theorem controlled.use (h : controlled p ν) : admissible p ν := by
  intro η live
  obtain ⟨D,big,cap⟩ := h η live
  have pd := zero_lt_one.trans_le big
  exact ⟨D,pd,cap.mono fun _ hn _ mE => hn.event pd.le live.le mE⟩

theorem controlled.reindex (h : controlled p ν) {g : ℕ → ℕ} (t : Tendsto g atTop atTop) :
    controlled p (fun n => ν (g n)) := by
  intro η live
  obtain ⟨D,big,cap⟩ := h η live
  exact ⟨D,big,t.eventually cap⟩

theorem controlled.add_cut (h : controlled p ν) (m : ℕ → ℕ)
    {g : ℕ → Path A × Path A → Path A} (mg : ∀ n, Measurable (g n))
    (joint_eq : ∀ n, (p.law.prod p.law).map (g n) = joint p.law (m n)) :
    controlled p (fun n => ((ν n).prod p.law).map (g n)) := by
  intro η live
  obtain ⟨D,big,cap⟩ := h _ (half_pos live)
  have pd := zero_lt_one.trans_le big
  have small := div_pos (half_pos live) pd
  obtain ⟨B,hB,outer⟩ := p.one_cut (fun n => (m n:ℤ)) _ small
  refine ⟨D*B,one_le_mul_of_one_le_of_one_le big hB,?_⟩
  filter_upwards [cap] with n hn
  have inner := (hn.independent p.law).map (mg n)
  rw [joint_eq] at inner
  have bound := (outer n).trans inner pd.le small.le (half_pos live).le
  rwa [mul_div_cancel₀ _ pd.ne',add_halves] at bound

theorem controlled.extend (h : controlled p ν) (m : ℕ → ℕ) :
    controlled p (fun n => glue (m n) (ν n) p.law) :=
  h.add_cut m (fun n => measurable_joinAt (m n)) (fun n => glue_joint (m n) p)

theorem controlled.prepend [∀ n, IsProbabilityMeasure (ν n)] (h : controlled p ν)
    (m : ℕ → ℕ) : controlled p (fun n => glue (m n) p.law (ν n)) := by
  have eq (P : Measure (Path A)) [IsProbabilityMeasure P] (n : ℕ) :
      (P.prod p.law).map (joinAt (m n) ∘ Prod.swap) = glue (m n) p.law P := by
    rw [←Measure.map_map (measurable_joinAt _) measurable_swap,Measure.prod_swap]
    rfl
  have a := h.add_cut m (g := fun n => joinAt (m n) ∘ Prod.swap)
    (fun n => (measurable_joinAt _).comp measurable_swap)
    (fun n => (eq p.law n).trans (glue_joint (m n) p))
  simp_rw [eq] at a
  exact a

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! Four independent parts: a target, a probe word, a rotation
word with optional perturbation, and an unrestricted future. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A : Type*} [MeasurableSpace A]
    (p : Process A) (ν : ℕ → Measure (Path A)) [∀ n, IsProbabilityMeasure (ν n)]

def suffixLaw (m : ℕ) := glue m p.law (glue m (ν m) p.law)
def law (n m : ℕ) := glue n p.law (suffixLaw p ν m)

instance suffix_prob (m : ℕ) : IsProbabilityMeasure (suffixLaw p ν m) := by
  unfold suffixLaw
  infer_instance

instance prob (n m : ℕ) : IsProbabilityMeasure (law p ν n m) := by
  unfold law
  infer_instance

theorem controlled_actual : controlled p (fun _ => p.law) := by
  intro η pos
  obtain ⟨D,big,all⟩ := Uniformly.refl (fun _ : Unit => p.law) η pos
  exact ⟨D,big,Eventually.of_forall fun _ => all ()⟩

theorem price (control : controlled p ν) {g : ℕ → ℕ} (live : Tendsto g atTop atTop) :
    admissible p (fun n => law p ν n (g n)) := by
  have a : controlled p (fun n => glue (g n) (ν (g n)) p.law) :=
    (control.reindex live).extend g
  have b : controlled p (fun n => suffixLaw p ν (g n)) := a.prepend g
  exact (b.prepend id).use

variable [MeasurableSingletonClass A] [Fintype A]

theorem initial (g : ℕ → ℕ) : target p (fun n => law p ν n (g n)) := by
  intro n x
  let W := (words A n).atPoint x
  have e : joinAt (A := A) n ⁻¹' W = W ×ˢ univ := by
    ext u
    change (block 0 n (joinAt n u) = block 0 n x) ↔
      (block 0 n u.1 = block 0 n x ∧ u.2 ∈ (univ : Set (Path A)))
    rw [front_block]
    simp
  change p.law.real W = ((p.law.prod (suffixLaw p ν (g n))).map (joinAt n)).real W
  rw [Measure.real,Measure.real,Measure.map_apply (measurable_joinAt _)
    (show MeasurableSet W from (words A n).meas x),e,Measure.prod_prod,measure_univ,mul_one]

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! A test sets a measurable region for each intervening word.
One finite reading suffices for this test, even when the region
depends on the entire intervening word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {n m : ℕ}

def pass (n : ℕ) (T : Word A m → Set (Space K)) : Set (Path A) :=
  {x | Natural.code r norm x ∈ T (block 0 m (MobiusOverlaps.Cuts.shift n x))}

theorem passage (n : ℕ) {T : Word A m → Set (Space K)} (meas : ∀ i, MeasurableSet (T i)) :
    ∃ mE : MeasurableSet (pass r norm n T), ∃ R,
      (((sourcePoint r norm).read R).pair (gap A n m)).refines (flag (pass r norm n T) mE) := by
  let F (i : Word A m) : Set (Disk K) := Subtype.val ⁻¹' T i
  have mf (i : Word A m) : MeasurableSet (F i) := measurable_subtype_coe (meas i)
  obtain ⟨R,read⟩ := Observation.common_reading (fun i => flag (F i) (mf i)) Finset.univ
  let O := ((sourcePoint r norm).read R).pair (gap A n m)
  have same (x y : Path A) (hy : y ∈ O.atPoint x) :
      x ∈ pass r norm n T ↔ y ∈ pass r norm n T := by
    let i := block 0 m (MobiusOverlaps.Cuts.shift n x)
    have eq : block 0 m (MobiusOverlaps.Cuts.shift n y) = i := hy.2
    simp only [pass,mem_setOf_eq,eq]
    exact (Decision.flag_iff _).mp (read i (Finset.mem_univ i))
      (point r norm x) (point r norm y) hy.1
  have mh := Angles.cells_measurable O (E := pass r norm n T)
    (fun x hx y hy => (same x y hy).mp hx)
  exact ⟨mh,R,(Decision.flag_iff _).mpr same⟩

def response (n : ℕ) (T : Word A m → Set (Space K)) (z : Path A) : Set (Path A) :=
  {x | Natural.B s c n z + (multiply s n z).act (Natural.code r norm x) ∈ T (block 0 m x)}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem evaluation (n : ℕ) (x y : Path A) (T : Word A m → Set (Space K)) :
    joinAt n (x,y) ∈ pass r norm n T ↔ y ∈ response r norm n T x := by
  have head := inserted_code r norm (n,x) y
  change Natural.code r norm (joinAt n (x,y)) =
    Natural.B s c n x + (multiply s n x).act (Natural.code r norm y) at head
  have eq : block 0 m (MobiusOverlaps.Cuts.shift n (joinAt n (x,y))) = block 0 m y :=
    funext fun _ => fresh_tail n x y _ (by omega)
  simp only [pass,response,mem_setOf_eq,head,eq]

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! Under the test law the conditional response on a word is just
the suffix probability of passing that prefix map. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m : ℕ} {x y : Path A} {T : Word A m → Set (Space K)}

theorem same_response (same : block 0 n x = block 0 n y) :
    response r norm n T x = response r norm n T y := by
  unfold response
  rw [Natural.same_translation same,multiply_depends s n same]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem joint_event (z : Path A) :
    joinAt n ⁻¹' ((words A n).atPoint z ∩ pass r norm n T) =
      ((words A n).atPoint z) ×ˢ response r norm n T z := by
  ext ⟨u,v⟩
  change (block 0 n (joinAt n (u,v)) = block 0 n z ∧ joinAt n (u,v) ∈ pass r norm n T) ↔
    (block 0 n u = block 0 n z ∧ v ∈ response r norm n T z)
  rw [front_block,evaluation]
  exact and_congr_right fun hit => by rw [same_response r norm hit]

variable (p : Process A) (ν : ℕ → Measure (Path A)) [∀ j, IsProbabilityMeasure (ν j)]

theorem exact_response {T : Word A (2*m) → Set (Space K)}
    (meas : ∀ i, MeasurableSet (T i)) (n : ℕ) (z : Path A) :
    (law p ν n m).real ((words A n).atPoint z ∩ pass r norm n T) =
      (law p ν n m).real ((words A n).atPoint z) *
        (suffixLaw p ν m).real (response r norm n T z) := by
  obtain ⟨mE,_⟩ := passage r norm n meas
  have eq : p.law.real ((words A n).atPoint z) =
      (law p ν n m).real ((words A n).atPoint z) := initial p ν (fun _ => m) n z
  rw [←eq,law,glue,map_measureReal_apply (measurable_joinAt _)
    (((words A n).meas z).inter mE),joint_event,measureReal_prod_prod]

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! The number of geometric centers or mesh depths need not be
bounded. A binary request only specifies two subsets of the finite
target vocabulary and one of finitely many error thresholds. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {X : Type*} [MeasurableSpace X] (P : Measure (Path A))

def solves (P : Measure (Path A)) (n : ℕ) (a : ℝ)
    (Y Z : Set (Word A n)) (E : Set (Path A)) :=
  (∀ x, block 0 n x ∈ Y → 3/4 * P.real ((words A n).atPoint x) ≤
    P.real ((words A n).atPoint x ∩ E)) ∧
  (∀ x, block 0 n x ∈ Z → P.real ((words A n).atPoint x ∩ E) ≤
    tolerance (a+a)/2 * P.real ((words A n).atPoint x))

def answers (P : Measure (Path A)) (O : Cells (Path A)) (n : ℕ) (a : ℝ)
    (Y Z : Set (Word A n)) :=
  ∃ E : Set (Path A), ∃ mE : MeasurableSet E, O.refines (flag E mE) ∧ solves P n a Y Z E

theorem simultaneous (Y : Observation (Path A) X) (G : Cells (Path A)) (J n : ℕ) (κ : ℝ) :
    ∃ R, ∀ L ≤ J, ∀ U V : Set (Word A n),
      (∃ B, answers P ((Y.read B).pair G) n (κ*L) U V) →
        answers P ((Y.read R).pair G) n (κ*L) U V := by
  let I := Fin (J+1) × Set (Word A n) × Set (Word A n)
  let ask := fun (i : I) B =>
    answers P ((Y.read B).pair G) n (κ*(i.1.val:ℝ)) i.2.1 i.2.2
  have choose (i : I) : ∃ B, (∃ R, ask i R) → ask i B := by
    by_cases h : ∃ R, ask i R
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨blank X,fun he => (h he).elim⟩
  choose B works using choose
  obtain ⟨R,ref⟩ := Observation.common_reading B Finset.univ
  refine ⟨R,?_⟩
  intro L le U V ok
  let i : I := (⟨L,Nat.lt_succ_of_le le⟩,U,V)
  obtain ⟨E,mE,seen,hit⟩ := works i ok
  refine ⟨E,mE,?_,hit⟩
  intro x y hy
  exact seen x ⟨ref i (Finset.mem_univ i) (Y.value x) hy.1,hy.2⟩

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! Transfer per-target acceptance estimates on the three-part
suffix to one binary request on the comparison law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A) (ν : ℕ → Measure (Path A)) [∀ j, IsProbabilityMeasure (ν j)]

def separate (Q : Measure (Path A)) (n m : ℕ) (a : ℝ) (Y Z : Set (Path A)) :=
  ∃ T : Word A (2*m) → Set (Space K), (∀ i, MeasurableSet (T i)) ∧
    (∀ z ∈ Y, 3/4 ≤ Q.real (response r norm n T z)) ∧
    (∀ z ∈ Z, Q.real (response r norm n T z) ≤ tolerance (a+a)/2)

theorem separate.answer {n m : ℕ} {a : ℝ} {Y Z : Set (Path A)}
    (h : separate r norm (suffixLaw p ν m) n m a Y Z) :
    ∃ R, answers (law p ν n m) (((sourcePoint r norm).read R).pair (gap A n (2*m))) n a
      (block 0 n '' Y) (block 0 n '' Z) := by
  obtain ⟨T,meas,yes,no⟩ := h
  obtain ⟨mE,R,seen⟩ := passage r norm n meas
  refine ⟨R,_,mE,seen,?_,?_⟩
  · rintro x ⟨z,hz,eq⟩
    rw [exact_response r norm p ν meas,mul_comm,same_response r norm eq.symm]
    exact mul_le_mul_of_nonneg_left (yes z hz) measureReal_nonneg
  rintro x ⟨z,hz,eq⟩
  rw [exact_response r norm p ν meas,mul_comm,same_response r norm eq.symm]
  exact mul_le_mul_of_nonneg_right (no z hz) measureReal_nonneg

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! The local geometric task involves only a center, a finite
list of separated rivals and the independent suffix. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable (ν : ℕ → Measure (Path A)) [∀ j, IsProbabilityMeasure (ν j)]

def packet (s : A → RatioMark K) (c : A → Space K) (V F : Plane K)
    (n j L : ℕ) (x : Path A) : Set (Path A) :=
  {z | z ∈ (Distribution.base s c V F n).atPoint x ∧ Probe.near s c V F n (j+L/2) x z}

def rival (s : A → RatioMark K) (c : A → Space K) (V F : Plane K)
    (n j L : ℕ) (a : ℝ) (x y : Path A) :=
  y ∈ (Distribution.base s c V F n).atPoint x ∧ Probe.near s c V F n j x y ∧
    ∃ z ∈ packet s c V F n j L x, ∃ w ∈ packet s c V F n j L y,
      Levels.far s c (Record.moving V F) n j a z w

def challenge (Q : Measure (Path A)) (V F : Plane K) (n m j L : ℕ) (a : ℝ) :=
  ∀ (x : Path A) (S : Finset (Path A)), (S.card:ℝ)*tolerance a ≤ 1 →
    (∀ y ∈ S, rival s c V F n j L a x y) →
    separate r (normalized norm V) Q n m a
      (packet s c V F n j L x) (⋃ y ∈ S, packet s c V F n j L y)

theorem succeeds {n m o M : ℕ} {κ low : ℝ}
    (h : ∀ j ≥ o, ∀ L : ℕ, Even L → M * low < L → L ≤ maxLength A K M n →
      challenge r norm (suffixLaw p ν m) V F n m j L (κ*L)) :
    Distribution.observed r norm V (law p ν n m) F n o (2*m) M κ low := by
  obtain ⟨R,common⟩ := simultaneous (law p ν n m) (sourcePoint r (normalized norm V))
    (gap A n (2*m)) ⌈maxLength A K M n⌉₊ n κ
  refine ⟨R,?_⟩
  intro j high L evenL long cap B cl S sub small x hx
  let D := S.filter (rival s c V F n j L (κ*L) x)
  have few : (D.card:ℝ)*tolerance (κ*L) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
      (tolerance_pos _).le).trans small
  have sep := h j high L evenL long cap x D few (fun _ hy => (Finset.mem_filter.mp hy).2)
  obtain ⟨E,mE,seen,yes,no⟩ := common L (Nat.cast_le.mp (cap.trans (Nat.le_ceil _))) _ _ (separate.answer r _ p ν sep)
  refine ⟨E,mE,seen,?_,?_⟩
  · intro z hz hit
    exact yes z ⟨z,⟨(cl x (sub hx) z hz).1,hit.2⟩,rfl⟩
  intro y hy diff z hz hit
  have hD : y ∈ D := by
    obtain ⟨v,w,left,right,apart⟩ := diff
    have pair := cl x (sub hx) y (sub hy)
    exact Finset.mem_filter.mpr ⟨hy,pair.1,pair.2,
      v,⟨(cl x (sub hx) v left.1).1,left.2⟩,
      w,⟨(cl y (sub hy) w right.1).1,right.2⟩,apart⟩
  exact no z ⟨z,mem_iUnion₂.mpr ⟨y,hD,(cl y (sub hy) z hz).1,hit.2⟩,rfl⟩

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! Both independent words have length one plus the integer
square root of the target length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution

def delay (n : ℕ) := Nat.sqrt n + 1

theorem delay_grows : Tendsto delay atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b^2)] with n high
  exact le_of_not_gt fun lt => not_lt_of_ge
    ((Nat.pow_le_pow_left lt.le 2).trans high) (Nat.lt_succ_sqrt' n)

theorem depth_short (B : ℕ) : Information.Short (fun n => B * delay n) := by
  intro ε pos
  filter_upwards [Information.sqrt_short.charge B pos] with n h
  rw [Nat.mul_comm,Nat.cast_mul]
  exact h

theorem depth_grows {B : ℕ} (pos : 0 < B) :
    Tendsto (fun n => B * delay n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (delay n) pos) delay_grows

theorem even_rows {κ : ℝ} (pos : 0 < κ) : ∃ M : ℕ, 0 < M ∧ Even M ∧ 16 ≤ κ * M := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16/κ)
  have pk : 0 < k := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 16/κ) hk)
  refine ⟨k+k,by omega,⟨k,rfl⟩,?_⟩
  have high := (div_lt_iff₀ pos).mp hk
  rw [Nat.cast_add]
  linarith only [high]

end Independent
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform packet tests on the independent suffix now suffice.
All sampling, absolute continuity and entropy bookkeeping is internal. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Independent
open Distribution
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable (ν : ℕ → Measure (Path A)) [∀ j, IsProbabilityMeasure (ν j)]

def preparation (V F : Plane K) :=
  ∃ B : ℕ, 0 < B ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 0 < M → ∃ L₀ : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ j ≥ B * delay n, ∀ L : ℕ, Even L → L₀ ≤ L →
      L ≤ maxLength A K M n →
        challenge r norm (suffixLaw p ν (delay n)) V F n (delay n) j L (κ*L)

theorem preparation.scheme (control : controlled p ν) (h : preparation r norm p ν V F) :
    Distribution.scheme r norm p V F := by
  obtain ⟨B,pB,κ,pos,ready⟩ := h
  obtain ⟨M,pM,even,large⟩ := even_rows pos
  obtain ⟨L₀,test⟩ := ready M pM
  let low : ℝ := max 32 L₀
  refine ⟨fun n => law p ν n (delay n),fun n => 2*delay n,fun n => B*delay n,M,κ,low,
    fun _ => inferInstance,price p ν control delay_grows,initial p ν delay,depth_short 2,
    depth_short B,depth_grows pB,pM,even,pos,large,le_max_left _ _,?_⟩
  have le : (L₀:ℝ) ≤ M * low := by
    have one : (1:ℝ) ≤ M := by exact_mod_cast pM
    exact (le_max_right _ _).trans (le_mul_of_one_le_left
      ((by norm_num : (0:ℝ) ≤ 32).trans (le_max_left _ _)) one)
  filter_upwards [test] with n hn
  exact succeeds r norm p ν fun j high L evenL long cap =>
    hn j high L evenL (Nat.cast_le.mp (le.trans long.le)) cap

theorem entry (contract : ∀ a, (s a).ratio < 1) (hp : p.Positive)
    (l : invariant s L) {b : A → Space K} (into : ∀ i, b i ∈ L)
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    (span : Probe.full Lᗮ (Natural.code r norm))
    (build : ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
      0 < rateOf (normalRotation v) p → strictAbove r norm p V →
      ∃ F, V ≤ F ∧ ∃ f : invariant s F, rateOf (normalRotation f) p = 0 ∧
        ∃ θ : ℕ → Measure (Path A), (∀ j, IsProbabilityMeasure (θ j)) ∧
          controlled p θ ∧ preparation r norm p θ V F) : onSpan l into p := by
  refine Distribution.entry r norm p contract hp l into pos eq span ?_
  intro V le v dim rate high
  obtain ⟨T,sub,f,zero,θ,prob,control,plan⟩ := build V le v dim rate high
  exact ⟨T,sub,f,zero,preparation.scheme r norm p θ control plan⟩

end Independent
end CutOverlaps.Dictionary.MetricCode
end
