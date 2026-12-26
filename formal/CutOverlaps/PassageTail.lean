import CutOverlaps.PassageStabilizer
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Metrizable.Urysohn

/-! A bounded window viewed sufficiently far ahead is exactly readable from the current observation. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

def shift_window (U : A → K) (r : ℕ) (W : Event A K) : EndEvent A K :=
  ⟨(fun z => step U r (Bridge.rightPad z.1,z.2)) ⁻¹' W.val,
    W.property.preimage ((step_m U r).comp
      ((Bridge.rightPad_m.comp measurable_fst).prodMk measurable_snd))⟩

theorem reads_forward (U : A → K) (n : ℕ) {W : Event A K} (w : Window m W.val) :
    (late U n (shift_window U m W)).val = step U (n+m) ⁻¹' W.val := by
  have f (z : Path A × K) :
      step U m (Bridge.rightPad (future z.1),z.2) ∈ W.val ↔ step U m z ∈ W.val := by
    have q := congrArg Prod.snd (same_view U m (future_pad (future z.1)) z.2)
    simp only [step]
    change z.2 * R U m (Bridge.rightPad (future z.1)) = z.2 * R U m z.1 at q
    rw [q]
    exact w _ _ (fun _ hi _ => Bridge.rightPad_future _ _ (by omega)) _
  ext z
  rw [mem_preimage,step_add]
  exact f (step U n z)

omit [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] in
theorem invariant_n (h : step U 1 ⁻¹' B = B) (n : ℕ) : step U n ⁻¹' B = B := by
  induction n with
  | zero => ext z; simp
  | succ n ih =>
    have e : step U (n+1) = step U 1 ∘ step U n := funext (step_add U n 1)
    rw [e,preimage_comp,h,ih]

end CutOverlaps.History.Junction.Rotor
end

/-! A summable sequence of approximations by observations gives one exact representation modulo a null set. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

open scoped symmDiff

theorem observable_limit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {C : Set X}
    (f : X → Y) (D : ℕ → Set Y) (m : ∀ j, MeasurableSet (D j))
    (small : ∀ j, μ.real ((f ⁻¹' D j) ∆ C) ≤ Bridge.scale j) :
    ∃ E : Set Y, MeasurableSet E ∧ C =ᵐ[μ] f ⁻¹' E := by
  let bad := fun j => (f ⁻¹' D j) ∆ C
  have sum : Summable fun j => μ.real (bad j) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) small
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have ok : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ bad j := by
    apply ae_eventually_notMem
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sum
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
    rw [←eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨liminf D atTop,MeasurableSet.measurableSet_liminf m,eventuallyEq_set.mpr ?_⟩
  filter_upwards [ok] with x hx
  rw [mem_preimage,mem_liminf_iff_eventually_mem]
  simp only [bad,mem_symmDiff,mem_preimage] at hx
  constructor
  · exact fun h => hx.mono fun j hj => by tauto
  intro q
  obtain ⟨j,h,e⟩ := (hx.and q).exists
  tauto

end CutOverlaps.History.Junction.Rotor
end

/-! Strict invariance shifts every finite approximation into every future field. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

open scoped symmDiff

theorem invariant_tail (p : Law A) (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (m : MeasurableSet B) (i : step U 1 ⁻¹' B = B) : Tail p ν U B := by
  choose r W win sm using fun j =>
    approx (p.μ.prod ν) (⟨B,m⟩ : Event A K) (Bridge.scale_pos j)
  intro n
  let D := fun j => shift_window U (r j) (W j)
  refine observable_limit (view U n) (fun j => (D j).val) (fun j => (D j).property) ?_
  intro j
  change (p.μ.prod ν).real ((late U n (shift_window U (r j) (W j))).val ∆ B) ≤ Bridge.scale j
  rw [reads_forward U n (win j)]
  have eq : (step U (n+r j) ⁻¹' (W j).val) ∆ B =
      step U (n+r j) ⁻¹' ((W j).val ∆ B) := by
    rw [preimage_symmDiff,invariant_n i]
  rw [eq,measureReal_def,(moves U p ν _).measure_preimage
    ((W j).property.symmDiff m).nullMeasurableSet]
  exact sm j

end CutOverlaps.History.Junction.Rotor
end

/-! A skew-invariant event represented by a group set forces each positive letter to stabilize that set. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

theorem generators {T : MeasuredSets ν}
    (e : B =ᵐ[p.μ.prod ν] Prod.snd ⁻¹' (T : Set K)) (i : step U 1 ⁻¹' B = B)
    (pos : Bridge.AllLetters p) (a : A) : U a ∈ stab T := by
  have v : step U 1 ⁻¹' B =ᵐ[p.μ.prod ν] step U 1 ⁻¹' (Prod.snd ⁻¹' (T : Set K)) :=
    (moves U p ν 1).quasiMeasurePreserving.ae e
  rw [i] at v
  have r : ∀ᵐ x ∂p.μ, ∀ᵐ g ∂ν, (g*U (x 0) ∈ T) = (g ∈ T) := by
    refine Measure.ae_ae_of_ae_prod (p:=fun z : Path A × K => (z.2 * U (z.1 0) ∈ T) = (z.2 ∈ T)) ?_
    filter_upwards [v.symm.trans e] with z hz
    change (z.2*R U 1 z.1 ∈ T) = (z.2 ∈ T) at hz
    rwa [R_one] at hz
  obtain ⟨x,l,q⟩ := letter r pos a
  rw [q] at l
  exact (distance_zero (rot (U a) T) T).mpr l

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem total {T : MeasuredSets ν} (gen : Dense (Subgroup.closure (range U) : Set K))
    (h : ∀ a, U a ∈ stab T) : ∀ k : K, k ∈ stab T := by
  have e : Subgroup.closure (range U) ≤ stab T :=
    (Subgroup.closure_le _).mpr (range_subset_iff.mpr h)
  exact fun k => closure_minimal e (stab_closed T) (gen k)

end CutOverlaps.History.Junction.Rotor
end

/-! Ergodicity follows by extending the stabilizer from the generators to the entire compact group. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem invariant_const {T : MeasuredSets ν} (h : ∀ g : K, g ∈ stab T) :
    (T : Set K) =ᵐ[ν] fun _ => 0 < ν T := by
  have q := fibre_volume ν measurable_id h
  filter_upwards [q] with g e
  change (g ∈ T) = (0 < ν ((g*·) ⁻¹' (T : Set K))) at e
  exact e.trans (congrArg (fun x : ℝ≥0∞ => 0 < x)
    ((measurePreserving_mul_left ν g).measure_preimage T.2.nullMeasurableSet))

theorem ergodic (U : A → K) (p : Law A) (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (gen : Dense (Subgroup.closure (range U) : Set K)) :
    Ergodic (step U 1) (p.μ.prod ν) := by
  refine ⟨moves U p ν 1,⟨?_⟩⟩
  intro B m i
  obtain ⟨T,t,_,e⟩ := (invariant_tail p ν m i).only tr pos gen
  have h := generators (T:=⟨T,t⟩) e i pos
  have c := invariant_const (total gen h)
  refine eventuallyConst_iff_exists_eventuallyEq.mpr ⟨0 < ν T,e.trans ?_⟩
  exact (measurePreserving_snd (μ:=p.μ) (ν:=ν)).quasiMeasurePreserving.ae c

end CutOverlaps.History.Junction.Rotor
end

/-! The ordinary completed future tail is trivial under the cut hypothesis alone, without positivity of letters. Use the singleton group. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

open TopologicalSpace

def Ordinary (p : Law A) (B : Set (Path A)) :=
  ∀ n : ℕ, ∃ D : Set (Stream A), MeasurableSet D ∧
    B =ᵐ[p.μ] (fun x => future (shift n x)) ⁻¹' D

variable [MeasurableSingletonClass A] [Countable A]

theorem ordinary_const (tr : CommonStates.Readout.Trivial p.pair)
    {B : Set (Path A)} (b : Ordinary p B) : EventuallyConst B (ae p.μ) := by
  let U := fun _ : A => (1:Unit)
  let ρ := Measure.haarMeasure
    (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts Unit)
  letI : IsProbabilityMeasure ρ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨D,d,e⟩ := b 0
  let F := (fun x => future (shift (0:ℕ) x)) ⁻¹' D
  have f : MeasurableSet F := (future_m.comp (measurable_shift _)) d
  let C : Event A Unit := ⟨Prod.fst ⁻¹' F,measurable_fst f⟩
  have t : Tail p ρ U C.val := by
    intro n
    obtain ⟨V,v,g⟩ := b n
    refine ⟨Prod.fst ⁻¹' V,measurable_fst v,?_⟩
    exact (measurePreserving_fst (μ:=p.μ) (ν:=ρ)).quasiMeasurePreserving.ae (e.symm.trans g)
  obtain ⟨c⟩ := capture tr t
  obtain ⟨φ,_,sample⟩ := c.sample
  have q : ∀ᵐ x ∂p.μ, Bridge.Close (c.H 0 ∘ φ) (fun _ => fibre ρ C x) := by
    filter_upwards [sample] with x hx
    simpa only [show ∀ n, R U n x = 1 from fun _ => Subsingleton.elim _ _,rot_one] using hx
  obtain ⟨y,hy⟩ := q.exists
  refine eventuallyConst_iff_exists_eventuallyEq.mpr ⟨y ∈ F,e.trans ?_⟩
  filter_upwards [q] with x hx
  obtain ⟨u,h⟩ := ((distance_zero _ _).mp (close_const (hx.symm.trans hy))).exists
  exact h

theorem ordinary (tr : CommonStates.Readout.Trivial p.pair)
    {B : Set (Path A)} (b : Ordinary p B) : p.μ B = 0 ∨ p.μ Bᶜ = 0 := by
  simpa only [eventuallyConst_set',ae_eq_empty,ae_eq_univ] using ordinary_const tr b

end CutOverlaps.History.Junction.Rotor
end

/-! Saturated events on the group are exactly pullbacks of events in the quotient. The quotient uses its canonical measurable structure. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

def origin (U : A → K) (z : Path A × K) : K ⧸ N U := QuotientGroup.mk' (N U) z.2

theorem saturated_iff {T : Set K} :
    Saturated U T ↔ ∃ W : Set (K ⧸ N U), T = QuotientGroup.mk' (N U) ⁻¹' W := by
  let f := QuotientGroup.mk' (N U)
  constructor
  · intro h
    refine ⟨f '' T,?_⟩
    apply Set.Subset.antisymm (subset_preimage_image f T)
    rintro g ⟨k,hk,e⟩
    have r : k⁻¹ * g ∈ N U := QuotientGroup.eq.mp e
    simpa using (h _ _ r).mpr hk
  rintro ⟨W,rfl⟩ g k hk
  have e : f g = f (g*k) := QuotientGroup.eq.mpr (by simpa using hk)
  change f (g*k) ∈ W ↔ f g ∈ W
  rw [e]

variable [MeasurableSpace A] [MeasurableSpace K]

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem quotient_m (H : Subgroup K) [H.Normal] :
    Measurable (QuotientGroup.mk' H) := QuotientGroup.measurable_coe

theorem origin_m (U : A → K) : Measurable (origin U) :=
  (quotient_m _).comp measurable_snd

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem quotient_measurableSet (H : Subgroup K) [H.Normal] (W : Set (K ⧸ H)) :
    MeasurableSet W ↔ MeasurableSet (QuotientGroup.mk' H ⁻¹' W) := Iff.rfl

end CutOverlaps.History.Junction.Rotor
end

/-! The quotient measurable structure agrees with its Borel structure under the Hausdorff assumption. The tail equivalence itself only needs the quotient measurable structure. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem origin_borel [T2Space K] (U : A → K) : BorelSpace (K ⧸ N U) := by
  letI : IsClosed (N U : Set K) := closed U
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  haveI : PolishSpace K := inferInstance
  exact QuotientGroup.borelSpace

theorem tail_quotient (U : A → K) (p : Law A) (ν : Measure K)
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (gen : Dense (Subgroup.closure (range U) : Set K)) (B : Set (Path A × K)) :
    Tail p ν U B ↔ ∃ W : Set (K ⧸ N U), MeasurableSet W ∧
      B =ᵐ[p.μ.prod ν] origin U ⁻¹' W := by
  rw [tail U p ν tr pos gen]
  constructor
  · rintro ⟨T,m,s,e⟩
    obtain ⟨W,rfl⟩ := saturated_iff.mp s
    exact ⟨W,(quotient_measurableSet _ _).mpr m,e⟩
  rintro ⟨W,m,e⟩
  exact ⟨_,(quotient_measurableSet _ _).mp m,saturated_iff.mpr ⟨W,rfl⟩,e⟩

end CutOverlaps.History.Junction.Rotor
end

/-! The field of events given by an observation, augmented by all ambient null events. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

@[implicit_reducible] def observed (μ : Measure X) (f : X → Y) : MeasurableSpace X where
  MeasurableSet' s := ∃ t : Set Y, MeasurableSet t ∧ s =ᵐ[μ] f ⁻¹' t
  measurableSet_empty := ⟨∅,MeasurableSet.empty,EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t,h,e⟩
    exact ⟨tᶜ,h.compl,ae_eq_set_compl_compl.mpr e⟩
  measurableSet_iUnion := by
    intro s h
    choose t m e using h
    refine ⟨⋃ i, t i,MeasurableSet.iUnion m,?_⟩
    rw [preimage_iUnion]
    exact Filter.EventuallyEq.countable_iUnion e

theorem observed_le (μ : Measure X) {f : X → Y} {g : X → Z}
    (h : MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap g inferInstance) :
    observed μ f ≤ observed μ g := by
  rintro s ⟨T,m,e⟩
  obtain ⟨D,d,b⟩ := h (s := f ⁻¹' T) ⟨T,m,rfl⟩
  exact ⟨D,d,by rwa [b]⟩

theorem observed_iff {μ : Measure X} {f : X → Y} {s : Set X} :
    MeasurableSet[observed μ f] s ↔ ∃ t : Set Y, MeasurableSet t ∧ s =ᵐ[μ] f ⁻¹' t := Iff.rfl

end CutOverlaps.History.Junction.Rotor
end

/-! Intersection of the decreasing, completed skew-product fields as an equality of sigma-algebras. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

omit [CompactSpace K] in
theorem observed_decreasing (U : A → K) (μ : Measure (Path A × K)) :
    Antitone fun n => observed μ (view U n) :=
  fun _ _ h => observed_le μ (decreasing U h)

omit [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    [MeasurableSingletonClass A] [Countable A] [TopologicalSpace K] [IsTopologicalGroup K]
    [SecondCountableTopology K] [BorelSpace K] in
theorem tail_iff_mem :
    Tail p ν U B ↔ MeasurableSet[⨅ n, observed (p.μ.prod ν) (view U n)] B :=
  by rw [MeasurableSpace.measurableSet_iInf]; rfl

theorem intersection (U : A → K) (p : Law A) (ν : Measure K)
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (gen : Dense (Subgroup.closure (range U) : Set K)) :
    (⨅ n, observed (p.μ.prod ν) (view U n)) = observed (p.μ.prod ν) (origin U) := by
  apply MeasurableSpace.ext
  intro s
  exact tail_iff_mem.symm.trans (tail_quotient U p ν tr pos gen s)

end CutOverlaps.History.Junction.Rotor
end

/-! The quotient is literally measurable from each raw observation. Sets in the raw intersection pull back from the quotient modulo null sets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

omit [MeasurableSingletonClass A] [Countable A] [CompactSpace K] in
theorem origin_in_views (U : A → K) (p : Law A) :
    MeasurableSpace.comap (origin U) inferInstance ≤
      ⨅ n, MeasurableSpace.comap (view U n) inferInstance := by
  obtain ⟨y,_⟩ := (ae_of_all p.μ (fun _ => trivial)).exists
  apply le_iInf
  intro n
  rintro s ⟨W,m,rfl⟩
  let T := QuotientGroup.mk' (N U) ⁻¹' W
  have mt : MeasurableSet T := (quotient_measurableSet _ _).mp m
  have st : Saturated U T := saturated_iff.mpr ⟨W,rfl⟩
  let f := fun z : Stream A × K => z.2 * (R U n y)⁻¹
  refine ⟨f ⁻¹' T,mt.preimage (measurable_snd.mul measurable_const),?_⟩
  ext z
  change z.2 * R U n z.1 * (R U n y)⁻¹ ∈ T ↔ z.2 ∈ T
  rw [mul_assoc,st _ _ (product_ratio U z.1 y n)]

theorem from_raw (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (gen : Dense (Subgroup.closure (range U) : Set K))
    (b : MeasurableSet[⨅ n, MeasurableSpace.comap (view U n) inferInstance] B) :
    ∃ D : Set (Path A × K), MeasurableSet[MeasurableSpace.comap (origin U) inferInstance] D ∧
      B =ᵐ[p.μ.prod ν] D := by
  have h : Tail p ν U B := by
    intro n
    obtain ⟨V,v,e⟩ := (MeasurableSpace.measurableSet_iInf.mp b) n
    exact ⟨V,v,by rw [e]⟩
  obtain ⟨W,m,e⟩ := (tail_quotient U p ν tr pos gen B).mp h
  exact ⟨_,⟨W,m,rfl⟩,e⟩

end CutOverlaps.History.Junction.Rotor
end

/-! The conditional expectation on the raw intersection agrees with conditioning on the initial quotient. This avoids computing conditional expectations on augmented fields that might contain ambient nonmeasurable subsets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable {X E : Type*} [m₀ : MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]

theorem same_conditioning {μ : Measure X} [IsFiniteMeasure μ] {m l : MeasurableSpace X}
    (sub : l ≤ m) (mb : m ≤ m₀)
    (rep : ∀ B : Set X, MeasurableSet[m] B → ∃ D : Set X,
      MeasurableSet[l] D ∧ B =ᵐ[μ] D) (f : X → E) :
    μ[f | m] =ᵐ[μ] μ[f | l] := by
  by_cases hf : Integrable f μ
  · refine EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq (g:=μ[f | l]) mb hf
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      ((stronglyMeasurable_condExp.mono sub).aestronglyMeasurable))
    intro s hs _
    obtain ⟨D,d,e⟩ := rep s hs
    rw [Measure.restrict_congr_set e]
    exact setIntegral_condExp (sub.trans mb) hf d
  simp only [condExp_of_not_integrable hf,EventuallyEq.rfl]

end CutOverlaps.History.Junction.Rotor
end

/-! The raw tail conditional expectation formula for use with reverse martingales. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

theorem tail_condExp (U : A → K) (p : Law A) (ν : Measure K)
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (gen : Dense (Subgroup.closure (range U) : Set K))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Path A × K → E) :
    (p.μ.prod ν)[f | ⨅ n, MeasurableSpace.comap (view U n) inferInstance] =ᵐ[p.μ.prod ν]
      (p.μ.prod ν)[f | MeasurableSpace.comap (origin U) inferInstance] := by
  refine same_conditioning (origin_in_views U p)
    ((iInf_le _ 0).trans (view_m U 0).comap_le) ?_ f
  exact fun _ b => from_raw tr pos gen b

end CutOverlaps.History.Junction.Rotor
end

/-! Stationarity, before any appeal to ergodicity, gives all integer shifts and permits translating an invariant set in either direction. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable {μ : Measure (Path A)} [IsProbabilityMeasure μ] {S : Set (Path A)}

omit [IsProbabilityMeasure μ] in
theorem stationary_shifts (mp : MeasurePreserving (shift 1) μ μ) (n : ℕ) :
    MeasurePreserving (shift n) μ μ ∧ MeasurePreserving (shift (-(n:ℤ))) μ μ := by
  have a : MeasurePreserving (shift n) μ μ := by
    simpa only [shift_iterate,mul_one] using mp.iterate n
  refine ⟨a,measurable_shift _,?_⟩
  have e := Measure.map_map (measurable_shift (-(n:ℤ))) (measurable_shift (n:ℤ)) (μ := μ)
  rwa [a.map_eq,←shift_add,add_neg_cancel,shift_zero,Measure.map_id] at e

omit [MeasurableSpace A] in
theorem fixed_shifts (i : shift 1 ⁻¹' S = S) (n : ℕ) :
    shift n ⁻¹' S = S ∧ shift (-(n:ℤ)) ⁻¹' S = S := by
  have a : shift n ⁻¹' S = S := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,shift_add,preimage_comp,i,ih]
  refine ⟨a,?_⟩
  calc
    _ = shift (-(n:ℤ)) ⁻¹' (shift n ⁻¹' S) := by rw [a]
    _ = S := by rw [←preimage_comp,←shift_add,neg_add_cancel,shift_zero,preimage_id_eq,id_eq]

theorem stationary_window (μ : Measure (Path A)) [IsProbabilityMeasure μ] (m : MeasurableSet S)
    (j : ℕ) : ∃ (T : Set (Path A)) (r : ℤ),
      MeasurableSet T ∧ MobiusOverlaps.Cuts.Window r T ∧ μ.real (T ∆ S) ≤ Bridge.scale j := by
  have cover : ∃ D : Set (Set (Path A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℤ => A) ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),?_⟩
    simp
  obtain ⟨T,hT,small⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (cylinder_ring A) cover generateFrom_measurableCylinders.symm m
      (ENNReal.ofReal_pos.mpr (Bridge.scale_pos j))
  obtain ⟨t,n,w⟩ := cylinder_window hT
  exact ⟨T,n,t,w,(ENNReal.toReal_lt_of_lt_ofReal small).le⟩

end CutOverlaps.History.Junction.Rotor
end

/-! Every invariant event has both a past and a future representative. A translated finite window followed by a summable limit suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable {μ : Measure (Path A)} [IsProbabilityMeasure μ] {S : Set (Path A)}

theorem fixed_read (mp : MeasurePreserving (shift 1) μ μ)
    (m : MeasurableSet S) (i : shift 1 ⁻¹' S = S)
    (f : Path A → Stream A) {pad : Stream A → Path A} (a : Measurable pad)
    {v : ℕ → ℤ} (pm : ∀ n, v n = n ∨ v n = -(n:ℤ))
    (reads : ∀ n : ℕ, ∀ x : Path A, ∀ j : ℤ, -(n:ℤ) < j → j < n →
      pad (f x) (j + v n) = x (j + v n)) :
    ∃ D : Set (Stream A), MeasurableSet D ∧ S =ᵐ[μ] f ⁻¹' D := by
  choose T r t w sm using stationary_window μ m
  let n := fun j => (r j).toNat + 1
  let D := fun j => (shift (v (n j)) ∘ pad) ⁻¹' T j
  refine observable_limit f D (fun j => (t j).preimage ((measurable_shift _).comp a)) ?_
  intro j
  let k := v (n j)
  have q : MeasurePreserving (shift k) μ μ ∧ shift k ⁻¹' S = S := by
    have u := stationary_shifts mp (n j)
    have z := fixed_shifts i (n j)
    unfold k
    rcases pm (n j) with e|e
    · rw [e]; exact ⟨u.1,z.1⟩
    rw [e]; exact ⟨u.2,z.2⟩
  have e : f ⁻¹' D j = shift k ⁻¹' T j := by
    ext x
    exact w j (shift k (pad (f x))) (shift k x)
      (fun l lo hi => reads _ x l (by unfold n; omega) (by unfold n; omega))
  have g : ((f ⁻¹' D j) ∆ S) = shift k ⁻¹' (T j ∆ S) := by
    rw [e,preimage_symmDiff,q.2]
  rw [g,measureReal_def,q.1.measure_preimage ((t j).symmDiff m).nullMeasurableSet]
  exact sm j

theorem fixed_both (mp : MeasurePreserving (shift 1) μ μ)
    (m : MeasurableSet S) (i : shift 1 ⁻¹' S = S) :
    (∃ D : Set (Stream A), MeasurableSet D ∧ S =ᵐ[μ] past ⁻¹' D) ∧
    (∃ D : Set (Stream A), MeasurableSet D ∧ S =ᵐ[μ] future ⁻¹' D) := by
  exact ⟨fixed_read mp m i past Bridge.leftPad_m (v:=fun n => -(n:ℤ)) (fun _ => .inr rfl)
      (fun n x j _ _ => Bridge.leftPad_past x (j + -(n:ℤ)) (by omega)),
    fixed_read mp m i future Bridge.rightPad_m (v:=fun n => (n:ℤ)) (fun _ => .inl rfl)
      (fun n x j _ _ => Bridge.rightPad_future x (j + (n:ℤ)) (by omega))⟩

end CutOverlaps.History.Junction.Rotor
end
