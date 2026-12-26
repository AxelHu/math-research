import CutOverlaps.PassageTail
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Trivial common information at the cut implies that the stationary shift itself is ergodic. Absolute continuity is not needed for this implication. -/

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

def halves (μ : Measure (Path A)) := μ.map (CommonStates.Process.cut 0)

theorem stationary_ergodic (mp : MeasurePreserving (shift 1) μ μ)
    (tr : CommonStates.Readout.Trivial (halves μ)) : Ergodic (shift 1) μ := by
  refine ⟨mp,⟨?_⟩⟩
  intro S m i
  obtain ⟨⟨D,d,e⟩,⟨T,t,h⟩⟩ := fixed_both mp m i
  let V : Set (Stream A × Stream A) := Prod.fst ⁻¹' D
  have co : CommonStates.Readout.CommonEvent (halves μ) V := by
    refine ⟨D,T,d,t,EventuallyEq.rfl,eventuallyEq_set.mpr ?_⟩
    have a : MeasurableSet {z : Stream A × Stream A | z ∈ V ↔ z.2 ∈ T} :=
      MeasurableSet.iff (measurable_fst d) (measurable_snd t)
    exact (ae_map_iff (CommonStates.Process.m_cut 0).aemeasurable a).mpr
      (eventuallyEq_set.mp (e.symm.trans h))
  have r : EventuallyConst V (ae (halves μ)) := eventuallyConst_set'.mpr (tr _ co)
  obtain ⟨c,hc⟩ := r.eventuallyEq_const
  exact eventuallyConst_iff_exists_eventuallyEq.mpr
    ⟨c,e.trans (ae_of_ae_map (CommonStates.Process.m_cut 0).aemeasurable hc)⟩

end CutOverlaps.History.Junction.Rotor
end

/-! The comparison of the two half-line laws is the same reverse domination used in the path-space interface. -/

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

def glue (z : Stream A × Stream A) : Path A :=
  splice 0 (Bridge.leftPad z.1,Bridge.rightPad z.2)

theorem glue_m : Measurable (glue (A:=A)) :=
  (measurable_splice 0).comp
    ((Bridge.leftPad_m.comp measurable_fst).prodMk (Bridge.rightPad_m.comp measurable_snd))

omit [MeasurableSpace A] in
theorem glue_sides (x y : Path A) : glue (past x,future y) = splice 0 (x,y) := by
  funext j
  by_cases h : j < 0
  · simpa only [glue,splice,if_pos h] using Bridge.leftPad_past x j h
  simpa only [glue,splice,if_neg h] using Bridge.rightPad_future y j (not_lt.mp h)

omit [MeasurableSpace A] in
theorem glue_cut : glue ∘ CommonStates.Process.cut (Λ:=A) 0 = id := by
  ext x i
  change glue (past x,future x) i = x i
  rw [glue_sides]
  simp [splice]

theorem ac_joint (ac : halves μ ≪ (halves μ).fst.prod (halves μ).snd) :
    μ ≪ joint μ 0 := by
  have a : (halves μ).map glue = μ := by
    rw [halves,Measure.map_map glue_m (CommonStates.Process.m_cut _),glue_cut,Measure.map_id]
  have f : (halves μ).fst = μ.map past := by
    rw [halves,Measure.fst,Measure.map_map measurable_fst (CommonStates.Process.m_cut _)]
    rfl
  have b : (halves μ).snd = μ.map future := by
    rw [halves,Measure.snd,Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
    rfl
  have e : ((halves μ).fst.prod (halves μ).snd).map glue = joint μ 0 := by
    rw [f,b,Measure.map_prod_map _ _ past_m future_m,
      Measure.map_map glue_m (past_m.prodMap future_m),joint]
    exact congrArg (Measure.map · (μ.prod μ)) (funext fun z => glue_sides z.1 z.2)
  have h := ac.map glue_m
  rwa [a,e] at h

end CutOverlaps.History.Junction.Rotor
end

/-! The compact-group bridge-tail lemma with exactly the stationary assumptions on the symbolic measure. Ergodicity is deduced, and the domination concerns the actual two half-lines. -/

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

def stationaryLaw {μ : Measure (Path A)} [IsProbabilityMeasure μ]
    (stat : μ.map (shift 1) = μ)
    (ac : halves μ ≪ (halves μ).fst.prod (halves μ).snd)
    (tr : CommonStates.Readout.Trivial (halves μ)) : Law A where
  μ := μ
  erg := stationary_ergodic ⟨measurable_shift _,stat⟩ tr
  ac := ac_joint ac

theorem bridge_tail (U : A → K) (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (stat : μ.map (shift 1) = μ)
    (ac : halves μ ≪ (halves μ).fst.prod (halves μ).snd)
    (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ a, μ {x | x 0 = a} ≠ 0)
    (gen : Dense (Subgroup.closure (range U) : Set K)) :
    (Antitone fun n => observed (μ.prod ν) (view U n)) ∧
    (⨅ n, observed (μ.prod ν) (view U n)) = observed (μ.prod ν) (origin U) ∧
    (∀ D : Set (Path A), (∀ n : ℕ, ∃ T : Set (Stream A), MeasurableSet T ∧
      D =ᵐ[μ] (fun x => future (shift n x)) ⁻¹' T) → μ D = 0 ∨ μ Dᶜ = 0) ∧
    Ergodic (step U 1) (μ.prod ν) := by
  let p := stationaryLaw stat ac tr
  exact ⟨observed_decreasing U _,intersection U p ν tr pos gen,
    fun _ b => ordinary (p:=p) tr b,ergodic U p ν tr pos gen⟩

end CutOverlaps.History.Junction.Rotor
end

/-! Skew motion by one letter over a stationary process. The fibre is any measurable space, and no domination is assumed at the cut. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal symmDiff
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure (Path A)} {ν : Measure Y} {B : Set (Path A × Y)}
    {x y : Path A} {r : A → Y ≃ᵐ Y} {g : Y} {n : ℕ}

def forward (r : A → Y ≃ᵐ Y) (z : Path A × Y) : Path A × Y :=
  (shift 1 z.1,r (z.1 0) z.2)

def backward (r : A → Y ≃ᵐ Y) (z : Path A × Y) : Path A × Y :=
  (shift (-1) z.1,(r (z.1 (-1))).symm z.2)

omit [MeasurableSpace A] in
@[simp] theorem forward_backward (r : A → Y ≃ᵐ Y) (z : Path A × Y) :
    forward r (backward r z) = z := by
  simp [forward,backward,shift,add_at]

omit [MeasurableSpace A] in
@[simp] theorem backward_forward (r : A → Y ≃ᵐ Y) (z : Path A × Y) :
    backward r (forward r z) = z := by
  simp [forward,backward,shift,add_at]

variable [Countable A] [MeasurableSingletonClass A]

theorem forward_m (r : A → Y ≃ᵐ Y) : Measurable (forward r) := by
  have h : Measurable (fun a : A × Y => r a.1 a.2) :=
    measurable_from_prod_countable_right fun i => (r i).measurable
  have q : Measurable (fun z : Path A × Y => (z.1 (0:ℤ),z.2)) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  exact ((measurable_shift _).comp measurable_fst).prodMk (h.comp q)

theorem backward_m (r : A → Y ≃ᵐ Y) : Measurable (backward r) := by
  have h : Measurable (fun a : A × Y => (r a.1).symm a.2) :=
    measurable_from_prod_countable_right fun i => (r i).symm.measurable
  have q : Measurable (fun z : Path A × Y => (z.1 (-1:ℤ),z.2)) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  exact ((measurable_shift _).comp measurable_fst).prodMk (h.comp q)

def motion (r : A → Y ≃ᵐ Y) : Path A × Y ≃ᵐ Path A × Y :=
  ⟨⟨forward r,backward r,backward_forward r,forward_backward r⟩,forward_m r,backward_m r⟩

theorem stationary [IsProbabilityMeasure μ] [SFinite ν]
    (mp : MeasurePreserving (shift 1) μ μ) (turn : ∀ a, MeasurePreserving (r a) ν ν) :
    MeasurePreserving (forward r) (μ.prod ν) (μ.prod ν) :=
  mp.skew_product (g:=fun x g => r (x 0) g) (forward_m r).snd
    (ae_of_all _ fun x => (turn (x 0)).map_eq)

end CutOverlaps.History.Junction.Span
end

/-! A forward window of radius n sees the future after n steps. A backward window sees the past. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal symmDiff
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure (Path A)} {ν : Measure Y} {B : Set (Path A × Y)}
    {x y : Path A} {r : A → Y ≃ᵐ Y} {g : Y} {n : ℕ}

omit [MeasurableSpace A] in
theorem near_future (r : A → Y ≃ᵐ Y) (n : ℕ) (x : Path A) (g : Y) :
    let a := (forward r)^[n] (Bridge.rightPad (future x),g)
    let b := (forward r)^[n] (x,g)
    a.2 = b.2 ∧ ∀ i : ℤ, -(n:ℤ) ≤ i → a.1 i = b.1 i := by
  induction n with
  | zero => exact ⟨rfl,fun i h => Bridge.rightPad_future x i (by omega)⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply',forward,shift]
    exact ⟨congrArg₂ (fun i k => r i k) (ih.2 0 (by omega)) ih.1,
      fun i hi => ih.2 (i+1) (by omega)⟩

omit [MeasurableSpace A] in
theorem near_past (r : A → Y ≃ᵐ Y) (n : ℕ) (x : Path A) (g : Y) :
    let a := (backward r)^[n] (Bridge.leftPad (past x),g)
    let b := (backward r)^[n] (x,g)
    a.2 = b.2 ∧ ∀ i : ℤ, i < n → a.1 i = b.1 i := by
  induction n with
  | zero => exact ⟨rfl,fun i h => Bridge.leftPad_past x i (by omega)⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply',backward,shift]
    exact ⟨congrArg₂ (fun i k => (r i).symm k) (ih.2 (-1) (by omega)) ih.1,
      fun i hi => ih.2 (i+(-1)) (by omega)⟩

omit [MeasurableSpace A] [MeasurableSpace Y] in
theorem equal_window {a b : Path A × Y} (w : Window n B)
    (e : a.2 = b.2) (p : ∀ i : ℤ, -(n:ℤ) ≤ i → i < n → a.1 i = b.1 i) :
    a ∈ B ↔ b ∈ B := by
  rcases a with ⟨u,g⟩
  rcases b with ⟨v,k⟩
  change g = k at e
  subst k
  exact w _ _ p _

end CutOverlaps.History.Junction.Span
end

/-! Invariance modulo null sets permits translating the approximating windows by arbitrary iterates without changing their errors. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal symmDiff
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure (Path A)} {ν : Measure Y} {B : Set (Path A × Y)}
    {x y : Path A} {r : A → Y ≃ᵐ Y} {g : Y} {n : ℕ}

theorem stationary_iterate {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {T : X → X} {S : Set X}
    (m : MeasurePreserving T μ₀ μ₀) (e : T ⁻¹' S =ᵐ[μ₀] S) (n : ℕ) :
    T^[n] ⁻¹' S =ᵐ[μ₀] S := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [Function.iterate_succ,preimage_comp]
    exact (show T ⁻¹' (T^[n] ⁻¹' S) =ᵐ[μ₀] T ⁻¹' S from m.quasiMeasurePreserving.ae ih).trans e

variable [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

theorem represent (m : MeasurableSet B)
    {T : Path A × Y → Path A × Y} (s : MeasurePreserving T (μ.prod ν) (μ.prod ν))
    (e : T ⁻¹' B =ᵐ[μ.prod ν] B)
    (f : Path A → Stream A) {pad : Stream A → Path A} (a : Measurable pad)
    (reads : ∀ (r : ℕ) (W : Event A Y), Window r W.val →
      ∀ x g, T^[r] (pad (f x),g) ∈ W.val ↔ T^[r] (x,g) ∈ W.val) :
    ∃ D : Set (Stream A × Y), MeasurableSet D ∧
      B =ᵐ[μ.prod ν] (fun z : Path A × Y => (f z.1,z.2)) ⁻¹' D := by
  choose r W win cost using fun j =>
    approx (μ.prod ν) (⟨B,m⟩ : Event A Y) (Bridge.scale_pos j)
  let D := fun j => (fun z : Stream A × Y => T^[r j] (pad z.1,z.2)) ⁻¹' (W j).val
  have d (j) : MeasurableSet (D j) :=
    (W j).property.preimage ((s.iterate _).measurable.comp
      ((a.comp measurable_fst).prodMk measurable_snd))
  refine observable_limit _ D d ?_
  intro j
  have eq : (fun z : Path A × Y => (f z.1,z.2)) ⁻¹' D j = T^[r j] ⁻¹' (W j).val :=
    Set.ext fun z => reads _ _ (win j) z.1 z.2
  rw [eq]
  have h := measure_congr (ae_eq_set_symmDiff (ae_eq_refl (T^[r j] ⁻¹' (W j).val))
    (stationary_iterate s e (r j)).symm)
  have z : T^[r j] ⁻¹' ((W j).val ∆ B) =
      (T^[r j] ⁻¹' (W j).val) ∆ (T^[r j] ⁻¹' B) := by rw [preimage_symmDiff]
  have b := (h.trans (congrArg (μ.prod ν) z.symm)).trans
    ((s.iterate (r j)).measure_preimage ((W j).property.symmDiff m).nullMeasurableSet)
  exact (congrArg ENNReal.toReal b).trans_le (cost j)

end CutOverlaps.History.Junction.Span
end

/-! A skew-invariant event is simultaneously readable on either side of the cut together with the initial fibre coordinate. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal symmDiff
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure (Path A)} {ν : Measure Y} {B : Set (Path A × Y)}
    {x y : Path A} {r : A → Y ≃ᵐ Y} {g : Y} {n : ℕ}

variable [Countable A] [MeasurableSingletonClass A]

variable [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

theorem both (m : MeasurableSet B)
    (s : MeasurePreserving (forward r) (μ.prod ν) (μ.prod ν))
    (e : forward r ⁻¹' B =ᵐ[μ.prod ν] B) :
    (∃ D : Set (Stream A × Y), MeasurableSet D ∧
      B =ᵐ[μ.prod ν] (fun z : Path A × Y => (past z.1,z.2)) ⁻¹' D) ∧
    (∃ D : Set (Stream A × Y), MeasurableSet D ∧
      B =ᵐ[μ.prod ν] (fun z : Path A × Y => (future z.1,z.2)) ⁻¹' D) := by
  have b : MeasurePreserving (backward r) (μ.prod ν) (μ.prod ν) :=
    MeasurePreserving.symm (motion r) s
  have k : backward r ⁻¹' (forward r ⁻¹' B) = B := by
    ext z
    change forward r (backward r z) ∈ B ↔ z ∈ B
    rw [forward_backward]
  have e' : backward r ⁻¹' B =ᵐ[μ.prod ν] B := by
    have z : backward r ⁻¹' (forward r ⁻¹' B) =ᵐ[μ.prod ν] backward r ⁻¹' B :=
      b.quasiMeasurePreserving.ae e
    rw [k] at z
    exact z.symm
  refine ⟨represent m b e' past Bridge.leftPad_m ?_,represent m s e future Bridge.rightPad_m ?_⟩
  · intro n W w x g
    exact equal_window w (near_past r n x g).1 (fun i _ h => (near_past r n x g).2 i h)
  · intro n W w x g
    exact equal_window w (near_future r n x g).1 (fun i h _ => (near_future r n x g).2 i h)

end CutOverlaps.History.Junction.Span
end

/-! Under (T), an invariant event depends almost surely only on the fibre variable. No absolute continuity of the joint cut law is required. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal symmDiff
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure (Path A)} {ν : Measure Y} {B : Set (Path A × Y)}
    {x y : Path A} {r : A → Y ≃ᵐ Y} {g : Y} {n : ℕ}

variable [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

theorem common_const {S : Set (Path A)} (tr : CommonStates.Readout.Trivial (halves μ))
    (ld : ∃ D : Set (Stream A), MeasurableSet D ∧ S =ᵐ[μ] past ⁻¹' D)
    (rt : ∃ D : Set (Stream A), MeasurableSet D ∧ S =ᵐ[μ] future ⁻¹' D) :
    ∀ᵐ x ∂μ, x ∈ S ↔ 0 < μ S := by
  obtain ⟨D,d,e⟩ := ld
  obtain ⟨T,t,h⟩ := rt
  let V : Set (Stream A × Stream A) := Prod.fst ⁻¹' D
  have co : CommonStates.Readout.CommonEvent (halves μ) V := by
    refine ⟨D,T,d,t,EventuallyEq.rfl,eventuallyEq_set.mpr ?_⟩
    have a : MeasurableSet {z : Stream A × Stream A | z ∈ V ↔ z.2 ∈ T} :=
      MeasurableSet.iff (measurable_fst d) (measurable_snd t)
    exact (ae_map_iff (CommonStates.Process.m_cut 0).aemeasurable a).mpr
      (eventuallyEq_set.mp (e.symm.trans h))
  rcases tr _ co with z|z
  · have u : S =ᵐ[μ] (∅ : Set (Path A)) :=
      e.trans (ae_of_ae_map (CommonStates.Process.m_cut 0).aemeasurable z)
    rw [measure_congr u,measure_empty]
    simpa using eventuallyEq_set.mp u
  · have u : S =ᵐ[μ] (univ : Set (Path A)) :=
      e.trans (ae_of_ae_map (CommonStates.Process.m_cut 0).aemeasurable z)
    rw [measure_congr u,measure_univ]
    simpa using eventuallyEq_set.mp u

theorem sections {f : Path A → Stream A} {D : Set (Stream A × Y)}
    (d : MeasurableSet D)
    (e : B =ᵐ[μ.prod ν] (fun z : Path A × Y => (f z.1,z.2)) ⁻¹' D) :
    ∀ᵐ g ∂ν, ∃ T : Set (Stream A), MeasurableSet T ∧
      ((fun x => (x,g)) ⁻¹' B) =ᵐ[μ] f ⁻¹' T := by
  have u : ∀ᵐ g ∂ν, ∀ᵐ x ∂μ, ((x,g) ∈ B) = ((f x,g) ∈ D) :=
    Measure.ae_ae_of_ae_prod (p:=fun z : Y × Path A => (z.swap ∈ B) = ((f z.2,z.1) ∈ D))
      ((Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).quasiMeasurePreserving.ae e)
  filter_upwards [u] with g hg
  exact ⟨_,d.preimage (measurable_id.prodMk (measurable_const (a:=g))),hg⟩

variable [Countable A] [MeasurableSingletonClass A]

theorem split (tr : CommonStates.Readout.Trivial (halves μ)) (m : MeasurableSet B)
    (s : MeasurePreserving (forward r) (μ.prod ν) (μ.prod ν))
    (e : forward r ⁻¹' B =ᵐ[μ.prod ν] B) :
    ∃ D : Set Y, MeasurableSet D ∧ B =ᵐ[μ.prod ν] Prod.snd ⁻¹' D := by
  obtain ⟨⟨D,d,h⟩,⟨T,t,i⟩⟩ := both m s e
  let C := {g | 0 < μ ((fun x => (x,g)) ⁻¹' B)}
  have c : MeasurableSet C := measurableSet_lt measurable_const (measurable_measure_prodMk_right m)
  have a : MeasurableSet {z : Path A × Y | z ∈ B ↔ z.2 ∈ C} :=
    MeasurableSet.iff m (measurable_snd c)
  refine ⟨C,c,eventuallyEq_set.mpr ((Measure.ae_prod_iff_ae_ae a).mpr ?_)⟩
  refine (Measure.ae_ae_comm (p:=fun x g => (x,g) ∈ B ↔ g ∈ C) a).mpr ?_
  filter_upwards [sections d h, sections t i] with g hg ig
  exact common_const tr hg ig

end CutOverlaps.History.Junction.Span
end

/-! For a compact fibre group the generating condition is imposed only on letters of positive probability. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span
open Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable [CompactSpace K]
variable {ν : Measure K} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {B C : Set (Path A × K)} {T D : Set K}

variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass A] [Countable A] in
theorem positive_letter {q : Path A → Prop} (e : ∀ᵐ x ∂μ, q x)
    {a : A} (pos : μ {x | x 0 = a} ≠ 0) : ∃ x, q x ∧ x 0 = a := by
  by_contra ne
  exact pos (measure_mono_null (fun x hx h => ne ⟨x,h,hx⟩) (ae_iff.mp e))

theorem haar (U : A → K) (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (stat : μ.map (shift 1) = μ) (tr : CommonStates.Readout.Trivial (halves μ))
    (gen : Dense (Subgroup.closure (U '' {a | μ {x | x 0 = a} ≠ 0}) : Set K)) :
    Ergodic (step U 1) (μ.prod ν) := by
  letI := Rotor.right ν
  let r := fun a => MeasurableEquiv.mulRight (U a)
  have mp : MeasurePreserving (forward r) (μ.prod ν) (μ.prod ν) :=
    stationary ⟨measurable_shift _,stat⟩ (fun a => measurePreserving_mul_right ν (U a))
  have f : step U 1 = forward r := by
    funext z
    simp only [step,R_one,Nat.cast_one]
    rfl
  rw [f]
  refine ⟨mp,⟨?_⟩⟩
  intro B m i
  obtain ⟨D,d,e⟩ := split tr m mp (Filter.EventuallyEq.of_eq i)
  let T : MeasuredSets ν := ⟨D,d⟩
  have v : forward r ⁻¹' B =ᵐ[μ.prod ν] forward r ⁻¹' (Prod.snd ⁻¹' (T : Set K)) :=
    mp.quasiMeasurePreserving.ae e
  rw [i] at v
  have h : ∀ᵐ x ∂μ, ∀ᵐ g ∂ν, (g*U (x 0) ∈ T) = (g ∈ T) :=
    Measure.ae_ae_of_ae_prod (p:=fun z : Path A × K => (z.2 * U (z.1 0) ∈ T) = (z.2 ∈ T))
      (v.symm.trans e)
  have le : Subgroup.closure (U '' {a | μ {x | x 0 = a} ≠ 0}) ≤ stab T := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨x,l,q⟩ := positive_letter h ha
    rw [q] at l
    exact (distance_zero (rot (U a) T) T).mpr l
  have c := invariant_const (T:=T) (fun k => closure_minimal le (stab_closed T) (gen k))
  refine eventuallyConst_iff_exists_eventuallyEq.mpr ⟨0 < ν D,e.trans ?_⟩
  exact (measurePreserving_snd (μ:=μ) (ν:=ν)).quasiMeasurePreserving.ae c

end CutOverlaps.History.Junction.Span
end

/-! Effros measurability via open hits. Cartesian products are handled by countably many open rectangles, without choosing points measurably. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Pointwise
namespace CutOverlaps.History.Junction.Span

variable {Z X Y : Type*} [MeasurableSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    {F G : Z → Set X} {H : Z → Set Y}

def Hits (F : Z → Set X) : Prop :=
  ∀ O : Set X, IsOpen O → MeasurableSet {z | ∃ x ∈ F z, x ∈ O}

theorem hits_const (s : Set X) : Hits (fun _ : Z => s) := by
  intro O _
  exact MeasurableSet.const _

theorem hits_singleton [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : Z → X} (m : Measurable f) : Hits (fun z => {f z}) := by
  intro O o
  simpa only [mem_singleton_iff,exists_eq_left] using m o.measurableSet

theorem Hits.precomp {V : Type*} [MeasurableSpace V]
    (h : Hits F) {f : V → Z} (m : Measurable f) : Hits (fun z => F (f z)) :=
  fun _ o => m (h _ o)

theorem Hits.image (h : Hits F) {f : X → Y} (c : Continuous f) :
    Hits (fun z => f '' F z) := by
  intro O o
  simp only [exists_mem_image]
  exact h _ (o.preimage c)

theorem Hits.union (a : Hits F) (b : Hits G) : Hits (fun z => F z ∪ G z) := by
  intro O o
  have h : {z | ∃ x ∈ F z ∪ G z, x ∈ O} =
      {z | ∃ x ∈ F z, x ∈ O} ∪ {z | ∃ x ∈ G z, x ∈ O} := by
    ext
    simp only [mem_setOf_eq,mem_union,or_and_right,exists_or]
  rw [h]
  exact (a _ o).union (b _ o)

theorem Hits.countable {ι : Type*} [Countable ι] {f : ι → Z → Set X}
    (a : ∀ i, Hits (f i)) : Hits (fun z => ⋃ i, f i z) := by
  intro O o
  have h : {z | ∃ x ∈ ⋃ i, f i z, x ∈ O} = ⋃ i, {z | ∃ x ∈ f i z, x ∈ O} := by
    ext
    simp only [mem_setOf_eq,mem_iUnion]
    exact ⟨fun ⟨x,⟨i,m⟩,h⟩ => ⟨i,x,m,h⟩,fun ⟨i,x,m,h⟩ => ⟨x,⟨i,m⟩,h⟩⟩
  rw [h]
  exact MeasurableSet.iUnion (fun i => a i _ o)

theorem Hits.prod [SecondCountableTopology X] [SecondCountableTopology Y]
    (a : Hits F) (b : Hits H) : Hits (fun z => F z ×ˢ H z) := by
  intro O o
  choose U V u v i j l using fun p : O => isOpen_prod_iff.mp o p.val.1 p.val.2 p.property
  have f : (⋃ p : O, U p ×ˢ V p) = O := by
    refine Subset.antisymm (iUnion_subset l) ?_
    exact fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,i _,j _⟩
  obtain ⟨s,c,e⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : O => U p ×ˢ V p) (fun p => (u p).prod (v p))
  have q : {z | ∃ w ∈ F z ×ˢ H z, w ∈ O} = ⋃ p ∈ s,
      {z | ∃ x ∈ F z, x ∈ U p} ∩ {z | ∃ y ∈ H z, y ∈ V p} := by
    ext z
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,o'⟩
      obtain ⟨p,r⟩ := mem_iUnion.mp ((e.trans f).symm ▸ o' :
        (x,y) ∈ ⋃ p ∈ s, U p ×ˢ V p)
      obtain ⟨hp,hp'⟩ := mem_iUnion.mp r
      exact ⟨p,hp,⟨x,hx,hp'.1⟩,⟨y,hy,hp'.2⟩⟩
    rintro ⟨p,_,⟨x,hx,px⟩,⟨y,hy,py⟩⟩
    exact ⟨(x,y),⟨hx,hy⟩,l p ⟨px,py⟩⟩
  rw [q]
  exact MeasurableSet.biUnion c (fun p _ => (a _ (u p)).inter (b _ (v p)))

theorem Hits.pair [SecondCountableTopology X] [SecondCountableTopology Y]
    {W : Type*} [TopologicalSpace W] (a : Hits F) (b : Hits H)
    {f : X → Y → W} (c : Continuous (fun p : X × Y => f p.1 p.2)) :
    Hits (fun z => image2 f (F z) (H z)) := by
  have e : (fun z => image2 f (F z) (H z)) =
      fun z => (fun p : X × Y => f p.1 p.2) '' (F z ×ˢ H z) := by
    funext z
    ext w
    exact ⟨fun ⟨x,hx,y,hy,h⟩ => ⟨(x,y),⟨hx,hy⟩,h⟩,
      fun ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩ => ⟨x,hx,y,hy,h⟩⟩
  rw [e]
  exact (a.prod b).image c

end CutOverlaps.History.Junction.Span
end

/-! The span of a family of sets is the increasing union of finite rounds of addition and scalar multiplication. This transfers open-hit measurability to directions of affine hulls. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Pointwise
namespace CutOverlaps.History.Junction.Span

variable {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def round (s : Set E) : ℕ → Set E
  | 0 => s ∪ {0}
  | n+1 => round s n ∪ (round s n + round s n) ∪ (univ : Set ℝ) • round s n

theorem round_mono (s : Set E) : Monotone (round s) :=
  monotone_nat_of_le_succ fun _ _ hx => Or.inl (Or.inl hx)

theorem round_span (s : Set E) : (↑(Submodule.span ℝ s) : Set E) = ⋃ n, round s n := by
  ext v
  rw [mem_iUnion]
  let V := Submodule.span ℝ s
  constructor
  · intro h
    change v ∈ Submodule.span ℝ s at h
    induction h using Submodule.span_induction with
    | mem x hx => exact ⟨0,Or.inl hx⟩
    | zero => exact ⟨0,Or.inr rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨i,u⟩ := hx
      obtain ⟨j,w⟩ := hy
      exact ⟨max i j+1,Or.inl (Or.inr ⟨x,round_mono s (le_max_left _ _) u,
        y,round_mono s (le_max_right _ _) w,rfl⟩)⟩
    | smul c x _ hx =>
      obtain ⟨i,u⟩ := hx
      exact ⟨i+1,Or.inr ⟨c,mem_univ _,x,u,rfl⟩⟩
  rintro ⟨n,h⟩
  change v ∈ V
  induction n generalizing v with
  | zero =>
    rcases h with h|h
    · exact Submodule.subset_span h
    rw [show v = 0 from h]
    exact V.zero_mem
  | succ n ih =>
    rcases h with (h|⟨x,hx,y,hy,rfl⟩)|⟨c,_,x,hx,rfl⟩
    · exact ih _ h
    · exact V.add_mem (ih _ hx) (ih _ hy)
    · exact V.smul_mem _ (ih _ hx)

variable [MeasurableSpace Z] [SecondCountableTopology E] {F : Z → Set E}

theorem Hits.submodule (h : Hits F) : Hits (fun z => (↑(Submodule.span ℝ (F z)) : Set E)) := by
  simp_rw [round_span]
  refine Hits.countable (f:=fun n z => round (F z) n) ?_
  intro n
  induction n with
  | zero => exact h.union (hits_const {0})
  | succ n ih =>
    have a := ih.pair (f:=(· + ·)) ih continuous_add
    have b := (hits_const (univ : Set ℝ)).pair (f:=(· • ·)) ih continuous_smul
    exact (ih.union a).union b

theorem Hits.planes (h : Hits F) : Hits (fun z => (↑(affineSpan ℝ (F z)).direction : Set E)) := by
  simp_rw [direction_affineSpan,vectorSpan_def]
  exact (h.pair (f:=(· - ·)) h continuous_sub).submodule

end CutOverlaps.History.Junction.Span
end

/-! Use open tubes and Lebesgue measure on finite balls. A one-sided inclusion intertwining the fibre isometries suffices to make the tube events invariant modulo null sets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

def ballLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (n : ℕ) : Measure E :=
  volume.restrict (Metric.ball (0:E) n)

instance (n : ℕ) : IsFiniteMeasure (ballLaw E n) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem ball_preserving (R : E ≃ₗᵢ[ℝ] E) (n : ℕ) :
    MeasurePreserving R.toMeasurableEquiv (ballLaw E n) (ballLaw E n) := by
  have e : R ⁻¹' Metric.ball (0:E) n = Metric.ball (0:E) n := by
    ext x
    simp [Metric.mem_ball]
  have h := Measure.restrict_map (μ:=(volume : Measure E)) R.continuous.measurable
    (Metric.isOpen_ball (x:=(0:E)) (ε:=(n:ℝ))).measurableSet
  rw [R.measurePreserving.map_eq,e] at h
  exact ⟨R.toMeasurableEquiv.measurable,h.symm⟩

def tube (D : Path A → Set E) (ε : ℝ) : Set (Path A × E) :=
  {p | ∃ w ∈ D p.1, dist p.2 w < ε}

theorem tube_m (h : Hits D) (ε : ℝ) : MeasurableSet (tube D ε) := by
  have a : Hits (fun p : Path A × E => {p.2}) := hits_singleton measurable_snd
  have b : Hits (fun p : Path A × E => D p.1) := h.precomp measurable_fst
  have m := (a.prod b) {q : E × E | dist q.1 q.2 < ε} (isOpen_lt continuous_dist continuous_const)
  simpa only [tube,Prod.exists,mem_prod,mem_singleton_iff,mem_setOf_eq,exists_eq_left,
    and_assoc,exists_and_left] using m

variable [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ]

theorem tube_fibre (R : A → E ≃ₗᵢ[ℝ] E)
    (mp : MeasurePreserving (shift 1) μ μ) (tr : CommonStates.Readout.Trivial (halves μ))
    (h : Hits D)
    (le : ∀ᵐ x ∂μ, ∀ w ∈ D (shift 1 x), R (x 0) w ∈ D x)
    (ε : ℝ) (n : ℕ) : ∃ U : Set E, ∀ᵐ x ∂μ, ∀ᵐ v ∂ballLaw E n,
      (∃ w ∈ D x, dist v w < ε) ↔ v ∈ U := by
  let r := fun a => (R a).symm.toMeasurableEquiv
  let ν := ballLaw E n
  have m := tube_m h ε
  have s : MeasurePreserving (forward r) (μ.prod ν) (μ.prod ν) :=
    stationary mp (fun a => ball_preserving (R a).symm n)
  have b : forward r ⁻¹' tube D ε ≤ᵐ[μ.prod ν] tube D ε := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with z hz
    rintro ⟨w,hw,lt⟩
    refine ⟨R (z.1 0) w,hz w hw,?_⟩
    change dist ((R (z.1 0)).symm z.2) w < ε at lt
    rwa [←(R (z.1 0)).dist_map,LinearIsometryEquiv.apply_symm_apply] at lt
  have e := ae_eq_of_ae_subset_of_measure_ge b
    (s.measure_preimage m.nullMeasurableSet).ge (s.measurable m).nullMeasurableSet
    (measure_ne_top _ _)
  obtain ⟨U,_,i⟩ := split tr m s e
  exact ⟨U,Measure.ae_ae_of_ae_prod (p:=fun z : Path A × E => z ∈ tube D ε ↔ z.2 ∈ U)
    (eventuallyEq_set.mp i)⟩

end CutOverlaps.History.Junction.Span
end
