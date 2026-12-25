import CutOverlaps.RotationPacket

/-! Integrate a uniform or pointwise upper estimate over an independent cut. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit

variable {A : Type*} [MeasurableSpace A] {m : ℕ}
    {P Q : Measure (Path A)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set (Path A)}

theorem unit_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Set Ω) : μ.real B ≤ 1 :=
  (measureReal_mono (subset_univ B) (measure_ne_top _ _)).trans_eq probReal_univ

def row (m : ℕ) (E : Set (Path A)) (x : Path A) := {y | joinAt m (x,y) ∈ E}

theorem row_meas (m : ℕ) (me : MeasurableSet E) (x : Path A) :
    MeasurableSet (row m E x) :=
  me.preimage ((measurable_joinAt m).comp (measurable_const.prodMk measurable_id))

theorem bound (me : MeasurableSet E) {f : Path A → ℝ} (fi : Integrable f P)
    (h : ∀ x, Q.real (row m E x) ≤ f x) :
    (glue m P Q).real E ≤ ∫ x, f x ∂P := by
  have mt := me.preimage (measurable_joinAt m)
  have mg : Measurable (fun x => Q (row m E x)) := measurable_measure_prodMk_left mt
  have it : Integrable (fun x => Q.real (row m E x)) P := by
    refine (integrable_const (1:ℝ)).mono' mg.ennreal_toReal.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact unit_prob _ _
  refine le_trans ?_ (integral_mono it fi h)
  rw [glue,map_measureReal_apply (measurable_joinAt _) me]
  simp only [measureReal_def]
  rw [Measure.prod_apply mt,integral_toReal mg.aemeasurable
    (ae_of_all _ fun x => measure_lt_top Q (row m E x))]
  exact le_rfl

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! The exceptional set is charged once, regardless of the number of rivals. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Finset I} {E B W : Set Ω} {γ b d : ℝ}

theorem union_cost (f : I → Set Ω) (sub : E ⊆ Bᶜ ∪ ⋃ i ∈ S, f i)
    (ok : μ.real Bᶜ ≤ γ) (small : μ.real Wᶜ ≤ γ) :
    μ.real E ≤ γ+γ+∑ i ∈ S, μ.real (W ∩ f i) := by
  have cover : E ⊆ (Bᶜ ∪ Wᶜ) ∪ ⋃ i ∈ S, W ∩ f i := by
    intro x hx
    rcases sub hx with bad|hit
    · exact Or.inl (Or.inl bad)
    by_cases good : x ∈ W
    · obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hit
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,good,h⟩)
    exact Or.inl (Or.inr good)
  exact (measureReal_mono cover (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ok small))
      (measureReal_biUnion_finset_le S _)))

def mark (W : Set Ω) := W.indicator (fun _ => (1:ℝ))

omit [MeasurableSpace Ω] in
theorem mark_value (h : x ∈ W) : mark W x = 1 := indicator_of_mem h _

omit [MeasurableSpace Ω] in
theorem mark_nn (W : Set Ω) (x : Ω) : 0 ≤ mark W x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem mark_int (h : MeasurableSet W) : Integrable (mark W) μ :=
  (integrable_const _).indicator h

omit [IsProbabilityMeasure μ] in
theorem mark_mean (h : MeasurableSet W) : (∫ x, mark W x ∂μ) = μ.real W := by
  rw [mark,integral_indicator h,setIntegral_const,smul_eq_mul,mul_one]

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! The decision after two independent cuts is the decoded output. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

def result (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (x : Path A) (S : Finset (Path A)) (z : Path A) :=
  response r (normalized norm V) n (selector r norm p T V n m j h D ε x S) z

theorem selectable (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (x : Path A) (S : Finset (Path A)) (u : Word A (2*m)) :
    MeasurableSet (selector r norm p T V n m j h D ε x S u) :=
  measurable_accept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem measurable_result : MeasurableSet (result r norm p T V n m j h D ε x S z) := by
  obtain ⟨me,_⟩ := passage r (normalized norm V) n
    (selectable r norm p T V n m j h D ε x S)
  convert row_meas n me z using 1
  exact Set.ext fun y => (evaluation r (normalized norm V) n z y _).symm

theorem decoded (w i : Path A) :
    row m (row m (result r norm p T V n m j h D ε x S z) w) i =
    output r norm p T V n m j h D ε x S z w i :=
  by
    ext t
    simp only [row, result, output, mem_setOf_eq]
    exact accepted r norm p (T := T) (V := V) (n := n) (m := m) (j := j) (h := h)
      (D := D) (ε := ε) (x := x) (S := S) (z := z) w i t

theorem rejected (w i : Path A) :
    row m (row m (result r norm p T V n m j h D ε x S z)ᶜ w) i =
    (output r norm p T V n m j h D ε x S z w i)ᶜ :=
  by
    ext t
    simp only [row, result, output, mem_setOf_eq, mem_compl_iff]
    exact not_congr (accepted r norm p (T := T) (V := V) (n := n) (m := m) (j := j) (h := h)
      (D := D) (ε := ε) (x := x) (S := S) (z := z) w i t)

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! A finite sum of conditional costs can be charged separately. The outer
experiment also discards a common exceptional set before the union bound. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {A I : Type*} [MeasurableSpace A] {m : ℕ}
    {P Q : Measure (Path A)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E W : Set (Path A)} {S : Finset I} {γ b d : ℝ}

theorem sum_bound (me : MeasurableSet E) (g : Path A → ℝ) (f : I → Path A → ℝ)
    (ig : Integrable g P) (it : ∀ i ∈ S, Integrable (f i) P)
    (h : ∀ x, Q.real (row m E x) ≤ g x + ∑ i ∈ S, f i x) :
    (glue m P Q).real E ≤ (∫ x, g x ∂P) + ∑ i ∈ S, ∫ x, f i x ∂P := by
  have is : Integrable (fun x => ∑ i ∈ S, f i x) P := integrable_finset_sum S it
  refine (bound me (ig.add is) h).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add ig is,integral_finset_sum S it]

theorem sum_constant (me : MeasurableSet E) (f : I → Path A → ℝ)
    (it : ∀ i ∈ S, Integrable (f i) P)
    (h : ∀ x, Q.real (row m E x) ≤ γ + ∑ i ∈ S, f i x) :
    (glue m P Q).real E ≤ γ + ∑ i ∈ S, ∫ x, f i x ∂P := by
  simpa only [integral_const,probReal_univ,one_smul] using
    sum_bound me (fun _ => γ) f (integrable_const _) it h

theorem discarded (me : MeasurableSet E) (mw : MeasurableSet W)
    (good : P.real Wᶜ ≤ γ) (f : I → Set (Path A))
    (read : ∀ i ∈ S, MeasurableSet (f i))
    (small : ∀ i ∈ S, P.real (W ∩ f i) ≤ d) (pg : 0 < γ) (pb : 0 < b)
    (h : ∀ x ∈ W, Q.real (row m E x) ≤ γ+γ + ∑ i ∈ S, (mark (W ∩ f i) x + b)) :
    (glue m P Q).real E ≤ 3*γ+S.card*(d+b) := by
  have ig := (mark_int P mw.compl).add (integrable_const (γ+γ))
  have it (i) (hi : i ∈ S) : Integrable (fun x => mark (W ∩ f i) x + b) P :=
    (mark_int P (mw.inter (read i hi))).add (integrable_const b)
  refine (sum_bound me (fun x => mark Wᶜ x + (γ+γ)) (fun i x => mark (W ∩ f i) x + b)
    ig it ?_).trans (add_le_add ?_ ?_)
  · intro x
    by_cases hw : x ∈ W
    · exact (h x hw).trans (add_le_add_left (le_add_of_nonneg_left (mark_nn _ x)) _)
    refine (unit_prob Q _).trans (le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg
      (fun i _ => add_nonneg (mark_nn _ x) pb.le)))
    exact (mark_value (show x ∈ Wᶜ from hw)).symm.le.trans
      (le_add_of_nonneg_right (add_nonneg pg.le pg.le))
  · rw [integral_add (mark_int _ mw.compl) (integrable_const _),mark_mean _ mw.compl,
      integral_const,probReal_univ,one_smul]
    linarith only [good]
  · refine (Finset.sum_le_sum (g := fun _ => d+b) ?_).trans_eq ?_
    · intro i hi
      have m := mw.inter (read i hi)
      rw [integral_add (mark_int _ m) (integrable_const _),mark_mean _ m,
        integral_const,probReal_univ,one_smul]
      exact add_le_add_left (small _ hi) _
    rw [Finset.sum_const,nsmul_eq_mul]

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! The wrong packet is rejected uniformly in both prefix laws. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem constant_bound {P Q : Measure (Path A)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {E : Set (Path A)} (me : MeasurableSet E)
    (h : ∀ x, Q.real (row m E x) ≤ b) : (glue m P Q).real E ≤ b := by
  simpa only [integral_const,probReal_univ,one_smul] using bound me
    (integrable_const (μ := P) b) h

def no_shift (T : Finset (Axis K)) (V : Plane K) (D ε : ℝ) (h : ℕ) :=
  ∀ j : ℕ, ∀ v : Space K,
    p.law.real ((Book.table r (normalized norm V) p T j (h+h)
      (Arc.threshold D ε h))ᶜ ∩ Book.shifted r (normalized norm V) p T j (h+h)
      (Arc.lower D ε h) (PacketTest.width K+PacketTest.width K) v) ≤ tolerance (ε*h)

include q in
theorem false_bound (shifted : no_shift r norm p T V D ε h)
    (ok : z ∈ Independent.packet s c V F n j L y) (hy : y ∈ S)
    (rival : Independent.rival s c V F n j L a x y) (le : a+a+1 ≤ ε*h) :
    (suffixLaw p ν m).real (result r norm p T V n m j h D ε x S z) ≤ tolerance (a+a)/2 := by
  have me := measurable_result r norm p (T := T) (V := V) (n := n) (m := m) (j := j)
    (h := h) (D := D) (ε := ε) (x := x) (S := S) (z := z)
  refine le_trans (b := tolerance (ε*h)) ?_ ?_
  · unfold suffixLaw
    refine constant_bound me fun w => constant_bound (row_meas m me w) fun i => ?_
    rw [decoded]
    exact (measureReal_mono (false_case r norm p q (T := T) (D := D) (ε := ε)
      ok hy rival w i) (measure_ne_top _ _)).trans (shifted (PacketTest.level s m j w i) (PacketTest.shift s c V n m j y x w i))
  have le' := tolerance_anti le
  linarith only [le',PacketTest.twice (a+a)]

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! Keep track of the two exceptions before summing over rival packets.
The first cut supplies the probe, the second supplies the rotation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

structure Evidence (ν : ℕ → Measure (Path A)) (T : Finset (Axis K)) (V F : Plane K)
    (D ε b d γ : ℝ) (m h : ℕ) (W : Set (Path A)) (G : ℕ → Set (Path A)) : Prop where
  usual : ∀ j : ℕ, p.law.real
    (Book.table r (normalized norm V) p T j (h+h) (Arc.lower D ε h))ᶜ ≤ γ
  shifted : no_shift r norm p T V D ε h
  first : MeasurableSet W ∧ p.law.real Wᶜ ≤ γ
  probe : ∀ u : Form K, silent V u →
    p.law.real (W ∩ Strike.miss s c m (tolerance (ε/4*h)) u) ≤ tolerance (d*h)
  last : ∀ j, p.law.real (G j)ᶜ ≤ γ
  turn : ∀ l : ℝ → ℝ, (∀ z, l (multiply s m z).ratio ∈ Ioc (0:ℝ) 1) →
    ∀ θ ∈ Vᗮ, ‖θ‖ ≤ 2*Probe.size K → tolerance (ε/2*h) ≤ ‖Orbit.active F θ‖ →
      (∫ i, Transport.score r (normalized norm V) p T D ε G m h
        (PacketTest.width K+PacketTest.width K) l θ i ∂ν m) ≤ tolerance (b*h)

def fee (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (G : ℕ → Set (Path A)) (x w y : Path A) :=
  Transport.score r (normalized norm V) p T D ε G m h (PacketTest.width K+PacketTest.width K)
    (PacketTest.scale s m j w) (PacketTest.vector s c V n m j x y w)

theorem fee_int (Q : Measure (Path A)) [IsProbabilityMeasure Q] :
    Integrable (fee r norm p T V n m j h D ε G x w y) Q :=
  (Transport.known r (normalized norm V) p T D ε G m h (PacketTest.width K+PacketTest.width K)
    (PacketTest.scale s m j w) (PacketTest.vector s c V n m j x y w)).integrable Q

variable (ev : Evidence r norm p ν T V F D ε b d γ m h W G)
include ev q in
theorem middle (ok : z ∈ Independent.packet s c V F n j L x)
    (rivals : ∀ y ∈ S, Independent.rival s c V F n j L a x y) (w : Path A) :
    (glue m (ν m) p.law).real (row m (result r norm p T V n m j h D ε x S z)ᶜ w) ≤
      γ+γ + ∑ y ∈ S, ∫ i, fee r norm p T V n m j h D ε G x w y i ∂ν m := by
  refine sum_constant (row_meas m (measurable_result r norm p).compl w)
    (fee r norm p T V n m j h D ε G x w) (fun _ _ => fee_int _ _ _ _) fun i => ?_
  rw [rejected]
  exact union_cost p.law (fun y =>
    moveHit r norm p T V n m j h (Arc.threshold D ε h) x y w i)
    (true_case r norm p q (T := T) (D := D) (ε := ε) ok rivals w i)
    (ev.usual (PacketTest.level s m j w i)) (ev.last (PacketTest.level s m j w i))

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! One affine non-degeneracy estimate per rival, then one angular estimate
for every first prefix that survived this test. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}
variable (ev : Evidence r norm p ν T V F D ε b d γ m h W G)

def weak (s : A → RatioMark K) (c : A → Space K) (V F : Plane K)
    (n m j h : ℕ) (ε : ℝ) (x y : Path A) :=
  Strike.miss s c m (tolerance (ε/4*h)) (PacketTest.moving s c V F n j x y)

include ev q

theorem fee_mean (room : 4*a+2 ≤ L) (big : 4*a+1 ≤ ε/4*h)
    (hw : w ∈ W) (hy : Independent.rival s c V F n j L a x y) :
    (∫ i, fee r norm p T V n m j h D ε G x w y i ∂ν m) ≤
      mark (W ∩ weak s c V F n m j h ε x y) w + tolerance (b*h) := by
  by_cases bad : w ∈ weak s c V F n m j h ε x y
  · rw [mark_value (show w ∈ W ∩ weak s c V F n m j h ε x y from ⟨hw,bad⟩)]
    refine le_trans ?_ (le_add_of_nonneg_right (tolerance_pos _).le)
    have bound (i : Path A) : fee r norm p T V n m j h D ε G x w y i ≤ 1 := unit_prob p.law _
    have le := integral_mono (fee_int r norm p (ν m)) (integrable_const (1:ℝ)) bound
    simpa only [integral_const,probReal_univ,one_smul] using le
  obtain ⟨hv,le⟩ := vectors norm q.f q.v hy w m
  exact (ev.turn (PacketTest.scale s m j w) (PacketTest.unit r q.high w) _ hv le
    (amplitude q.f q.sub q.even room big hy bad)).trans
      (le_add_of_nonneg_left (mark_nn _ _))

theorem outer (ok : z ∈ Independent.packet s c V F n j L x)
    (rivals : ∀ y ∈ S, Independent.rival s c V F n j L a x y)
    (room : 4*a+2 ≤ L) (big : 4*a+1 ≤ ε/4*h) (pg : 0 < γ) :
    (suffixLaw p ν m).real (result r norm p T V n m j h D ε x S z)ᶜ ≤
      3*γ+S.card*(tolerance (d*h) + tolerance (b*h)) := by
  unfold suffixLaw
  refine discarded (measurable_result r norm p).compl ev.first.1 ev.first.2
    (weak s c V F n m j h ε x) (fun y _ => Strike.miss_meas _ _ _ _ _)
    (fun y _ => ev.probe (PacketTest.moving s c V F n j x y) (quiet q.v q.f q.sub))
    pg (tolerance_pos _) ?_
  intro w hw
  exact (middle r norm p q ev ok rivals w).trans (add_le_add_right
    (Finset.sum_le_sum (fun y hy => fee_mean r norm p q ev room big hw (rivals y hy))) _)

end Ballot
end CutOverlaps.Dictionary.MetricCode
end

/-! Acceptance and rejection bounds for the same observable test. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Ballot
open PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

def loss : ℝ := 1/32

theorem loss_pos : 0 < loss := by norm_num [loss]

structure SpaceFor (a ε b d : ℝ) (L h : ℕ) : Prop where
  room : 4*a+2 ≤ L
  big : 4*a+1 ≤ ε/4*h
  shift : a+a+1 ≤ ε*h
  first : a+4 ≤ d*h
  second : a+4 ≤ b*h

theorem total_cost {N : ℕ} (few : (N:ℝ)*tolerance a ≤ 1)
    (first : a+4 ≤ d*h) (second : a+4 ≤ b*h) :
    3*loss+N*(tolerance (d*h)+tolerance (b*h)) ≤ 1/4 := by
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (tolerance_anti first) (tolerance_anti second)) (Nat.cast_nonneg N)) _).trans ?_
  rw [Grid.tolerance_add,show tolerance 4 = 1/16 by norm_num [tolerance],loss]
  linarith only [few]

include q in
theorem succeeds (ev : Evidence r norm p ν T V F D ε b d loss m h W G)
    (enough : SpaceFor a ε b d L h) (n : ℕ) :
    Independent.challenge r norm (suffixLaw p ν m) V F n m j L a := by
  intro x S few rivals
  refine ⟨selector r norm p T V n m j h D ε x S,
    selectable r norm p T V n m j h D ε x S,?_,?_⟩
  · intro z hz
    have le := (outer r norm p q ev hz rivals enough.room enough.big loss_pos).trans
      (total_cost few enough.first enough.second)
    rw [probReal_compl_eq_one_sub (measurable_result r norm p)] at le
    change 3/4 ≤ (suffixLaw p ν m).real (result r norm p T V n m j h D ε x S z)
    linarith only [le]
  · intro z hz
    obtain ⟨y,hy,ok⟩ := mem_iUnion₂.mp hz
    exact false_bound r norm p q ev.shifted ok hy (rivals y hy) enough.shift

end Ballot
end CutOverlaps.Dictionary.MetricCode
end
