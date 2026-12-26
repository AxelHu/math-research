import CutOverlaps.JunctionStates
import CutOverlaps.JunctionTraces
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! The right skew product and the closed normal subgroup of differences. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

def R (U : A → K) (n : ℕ) (x : Path A) := ((chunk n x).map U).prod

def step (U : A → K) (n : ℕ) (z : Path A × K) :=
  (shift n z.1,z.2 * R U n z.1)

def view (U : A → K) (n : ℕ) (z : Path A × K) :=
  (future (shift n z.1),z.2 * R U n z.1)

variable [TopologicalSpace K] [IsTopologicalGroup K]

def differences (U : A → K) := range fun ab : A × A => U ab.1 * (U ab.2)⁻¹

def N (U : A → K) := (Subgroup.normalClosure (differences U)).topologicalClosure

instance normal (U : A → K) : (N U).Normal :=
  Subgroup.is_normal_topologicalClosure _

theorem closed (U : A → K) : IsClosed (N U : Set K) := isClosed_closure

def Saturated (U : A → K) (T : Set K) : Prop :=
  ∀ g h : K, h ∈ N U → (g*h ∈ T ↔ g ∈ T)

variable [MeasurableSpace A] [MeasurableSpace K]

def Tail (p : Law A) (ν : Measure K) (U : A → K) (B : Set (Path A × K)) :=
  ∀ n : ℕ, ∃ D : Set (Stream A × K), MeasurableSet D ∧
    B =ᵐ[p.μ.prod ν] (view U n ⁻¹' D)

end CutOverlaps.History.Junction.Rotor
end

/-! The product in word order gives a measurable cocycle. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

@[simp] theorem R_zero (U : A → K) (x : Path A) : R U 0 x = 1 := by simp [R,chunk]

@[simp] theorem R_one (U : A → K) (x : Path A) : R U 1 x = U (x 0) := by simp [R,chunk_one]

theorem R_add (U : A → K) (n m : ℕ) (x : Path A) :
    R U (n+m) x = R U n x * R U m (shift n x) := by
  simp only [R,chunk_add,List.map_append,List.prod_append]

@[simp] theorem step_zero (U : A → K) (z : Path A × K) : step U 0 z = z := by simp [step]

theorem step_add (U : A → K) (n m : ℕ) (z : Path A × K) :
    step U (n+m) z = step U m (step U n z) := by
  simp only [step,R_add,Nat.cast_add,add_at,mul_assoc]

theorem view_add (U : A → K) (n m : ℕ) (z : Path A × K) :
    view U (n+m) z = view U m (step U n z) := by
  simp only [view,step,R_add,Nat.cast_add,add_at,mul_assoc]

variable [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

omit [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K] [BorelSpace K] in
theorem R_m (U : A → K) (n : ℕ) : Measurable (R U n) := by
  intro S _
  exact chunk_m n (fun w => (w.map U).prod ∈ S)

theorem step_m (U : A → K) (n : ℕ) : Measurable (step U n) :=
  ((measurable_shift _).comp measurable_fst).prodMk
    (measurable_snd.mul ((R_m U n).comp measurable_fst))

theorem view_m (U : A → K) (n : ℕ) : Measurable (view U n) :=
  ((future_m.comp (measurable_shift _)).comp measurable_fst).prodMk
    (measurable_snd.mul ((R_m U n).comp measurable_fst))

end CutOverlaps.History.Junction.Rotor
end

/-! The Haar coordinate stays independent at every deterministic time. Inner automorphisms give right invariance even in the noncommutative case. -/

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

omit [SecondCountableTopology K] in
theorem right (ν : Measure K) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  constructor
  intro g
  let f := (MulAut.conj g⁻¹).toMonoidHom
  have co : Continuous f := by
    change Continuous (fun a => g⁻¹*a*(g⁻¹)⁻¹)
    fun_prop
  have p : MeasurePreserving f ν ν :=
    MonoidHom.measurePreserving co (MulAut.conj g⁻¹).surjective rfl
  have e : (fun a => g*a) ∘ f = (fun a => a*g) := by
    funext x
    change g * (g⁻¹*x*(g⁻¹)⁻¹) = x*g
    group
  exact e ▸ ((measurePreserving_mul_left ν g).comp p).map_eq

theorem moves (U : A → K) (p : Law A) (ν : Measure K)
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (step U n) (p.μ.prod ν) (p.μ.prod ν) := by
  letI := right ν
  exact (p.moves n).skew_product (g:=fun x g => g * R U n x)
    (step_m U n).snd (ae_of_all _ fun x => (measurePreserving_mul_right ν _).map_eq)

end CutOverlaps.History.Junction.Rotor
end

/-! Explicit backward motion removes the exact prefix product. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

def undo (U : A → K) (n : ℕ) (z : Path A × K) :=
  let x := shift (-(n:ℤ)) z.1
  (x,z.2 * (R U n x)⁻¹)

@[simp] theorem undo_step (U : A → K) (n : ℕ) (z : Path A × K) :
    undo U n (step U n z) = z := by simp [step,undo,back]

@[simp] theorem step_undo (U : A → K) (n : ℕ) (z : Path A × K) :
    step U n (undo U n z) = z := by simp [step,undo,ahead]

variable [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

theorem undo_m (U : A → K) (n : ℕ) : Measurable (undo U n) := by
  have m : Measurable (fun z : Path A × K => shift (-(n:ℤ)) z.1) :=
    (measurable_shift _).comp measurable_fst
  exact m.prodMk (measurable_snd.mul ((R_m U n).comp m).inv)

def motion (U : A → K) (n : ℕ) : Path A × K ≃ᵐ Path A × K :=
  ⟨⟨step U n,undo U n,undo_step U n,step_undo U n⟩,step_m U n,undo_m U n⟩

variable [CompactSpace K]

theorem moves_back (U : A → K) (p : Law A) (ν : Measure K)
    [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (undo U n) (p.μ.prod ν) (p.μ.prod ν) :=
  MeasurePreserving.symm (motion U n) (moves U p ν n)

end CutOverlaps.History.Junction.Rotor
end

/-! Reading a later observation from an earlier one. This proves nesting on raw fields and hence after completion. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

theorem same_view (U : A → K) (n : ℕ) (h : future x = future y) (g : K) :
    view U n (x,g) = view U n (y,g) := by
  have eq : chunk n x = chunk n y := by
    apply congrArg List.ofFn
    exact funext fun i => by simpa only [future_at] using congrFun h i.val
  have far : future (shift n x) = future (shift n y) := by
    funext i
    simpa only [future_at,shift,Nat.cast_add] using congrFun h (i+n)
  simp only [view,far,R,eq]

def advance (U : A → K) (n : ℕ) (z : Stream A × K) :=
  view U n (Bridge.rightPad z.1,z.2)

@[simp] theorem future_pad (s : Stream A) : future (Bridge.rightPad s) = s := by
  funext i
  simp [Bridge.rightPad]

theorem advance_view (U : A → K) (n m : ℕ) (z : Path A × K) :
    advance U m (view U n z) = view U (n+m) z := by
  rw [view_add]
  exact same_view U m (future_pad (future (shift n z.1))) (z.2 * R U n z.1)

variable [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

theorem advance_m (U : A → K) (n : ℕ) : Measurable (advance U n) :=
  (view_m U n).comp ((Bridge.rightPad_m.comp measurable_fst).prodMk measurable_snd)

theorem decreasing (U : A → K) :
    Antitone fun n => MeasurableSpace.comap (view U n) inferInstance := by
  intro n m e B h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨D,d,rfl⟩ := h
  refine ⟨_,advance_m U k d,?_⟩
  ext z
  simp only [mem_preimage,advance_view]

end CutOverlaps.History.Junction.Rotor
end

/-! Finite two-sided windows may use the whole initial group coordinate. They form a generating ring even when the coordinate spaces have no chosen topology. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

def Window (n : ℕ) (B : Set (Path A × K)) : Prop :=
  ∀ x y : Path A, (∀ i : ℤ, -(n:ℤ) ≤ i → i < n → x i = y i) →
    ∀ g : K, ((x,g) ∈ B ↔ (y,g) ∈ B)

theorem Window.mono (h : Window n B) (e : n ≤ m) : Window m B :=
  fun x y f => h x y (fun i l u => f i (by omega) (by omega))

variable [MeasurableSpace A] [MeasurableSpace K]

def windows (A K : Type*) [MeasurableSpace A] [MeasurableSpace K] :=
  {B : Set (Path A × K) | MeasurableSet B ∧ ∃ n, Window n B}

theorem window_ring : IsSetRing (windows A K) := by
  constructor
  · exact ⟨MeasurableSet.empty,0,fun _ _ _ _ => Iff.rfl⟩
  · rintro B C ⟨b,i,u⟩ ⟨c,j,v⟩
    refine ⟨b.union c,max i j,fun x y h g => ?_⟩
    exact or_congr (u.mono (le_max_left _ _) x y h g) (v.mono (le_max_right _ _) x y h g)
  rintro B C ⟨b,i,u⟩ ⟨c,j,v⟩
  refine ⟨b.diff c,max i j,fun x y h g => ?_⟩
  exact and_congr (u.mono (le_max_left _ _) x y h g) (not_congr (v.mono (le_max_right _ _) x y h g))

theorem generate :
    (inferInstance : MeasurableSpace (Path A × K)) = MeasurableSpace.generateFrom (windows A K) := by
  let d := MeasurableSpace.generateFrom (windows A K)
  have a : Measurable[d] (@Prod.fst (Path A) K) := by
    apply measurable_pi_lambda
    intro i S m
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨((measurable_pi_apply i).comp measurable_fst) m,i.natAbs+1,?_⟩
    intro x y h g
    change x i ∈ S ↔ y i ∈ S
    rw [h i (by omega) (by omega)]
  have b : Measurable[d] (@Prod.snd (Path A) K) := by
    intro S m
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨measurable_snd m,0,fun _ _ _ _ => Iff.rfl⟩
  exact le_antisymm (sup_le a.comap_le b.comap_le)
    (MeasurableSpace.generateFrom_le (fun _ h => h.1))

end CutOverlaps.History.Junction.Rotor
end

/-! Use the measurable ring to approximate any event in the skew product. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

abbrev Event (A K : Type*) [MeasurableSpace A] [MeasurableSpace K] :=
  {B : Set (Path A × K) // MeasurableSet B}

theorem approx (μ : Measure (Path A × K)) [IsFiniteMeasure μ]
    (B : Event A K) {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, ∃ W : Event A K, Window n W.val ∧ μ.real (W.val ∆ B.val) ≤ ε := by
  have h : ∃ D : Set (Set (Path A × K)), D.Countable ∧
      D ⊆ windows A K ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
      ⟨MeasurableSet.univ,0,fun _ _ _ _ => Iff.rfl⟩,?_⟩
    simp
  obtain ⟨W,⟨m,n,q⟩,a⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    window_ring h generate B.property (ENNReal.ofReal_pos.mpr pos)
  exact ⟨n,⟨W,m⟩,q,(ENNReal.toReal_lt_of_lt_ofReal a).le⟩

def pull (B : Event A K) {f : Path A × K → Path A × K} (m : Measurable f) :
    Event A K := ⟨f ⁻¹' B.val,m B.property⟩

def fibre (ν : Measure K) (B : Event A K) (x : Path A) : MeasuredSets ν :=
  ⟨Prod.mk x ⁻¹' B.val,B.property.preimage (measurable_const.prodMk measurable_id)⟩

def solid (A : Type*) [MeasurableSpace A] (T : MeasuredSets ν) : Event A K :=
  ⟨Prod.snd ⁻¹' (T : Set K),measurable_snd T.2⟩

theorem fibre_solid (T : MeasuredSets ν) (x : Path A) :
    fibre ν (solid A T) x = T := rfl

end CutOverlaps.History.Junction.Rotor
end

/-! Fibre distances measure symmetric differences under the fixed group measure. No measurable structure on the space of all Borel sets is required. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable [IsProbabilityMeasure ν] (B C : Event A K)

theorem distance_m {X : Type*} [MeasurableSpace X]
    {f g : X → Path A} (mf : Measurable f) (mg : Measurable g) :
    Measurable (fun x => dist (fibre ν B (f x)) (fibre ν C (g x))) := by
  let s : Set (X × K) := ((fun z => (f z.1,z.2)) ⁻¹' B.val) ∆
    ((fun z => (g z.1,z.2)) ⁻¹' C.val)
  have ms : MeasurableSet s :=
    (B.property.preimage ((mf.comp measurable_fst).prodMk measurable_snd)).symmDiff
    (C.property.preimage ((mg.comp measurable_fst).prodMk measurable_snd))
  exact (measurable_measure_prodMk_left (ν:=ν) ms).ennreal_toReal

theorem distance_le (s t : MeasuredSets ν) : dist s t ≤ 1 := measureReal_le_one

theorem distance_zero (s t : MeasuredSets ν) :
    dist s t = 0 ↔ (s : Set K) =ᵐ[ν] (t : Set K) := by
  rw [MeasuredSets.dist_def,measureReal_def,ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _),measure_symmDiff_eq_zero_iff]

theorem average (p : Law A) :
    (∫ x, dist (fibre ν B x) (fibre ν C x) ∂p.μ) =
      (p.μ.prod ν).real (B.val ∆ C.val) := by
  have m := B.property.symmDiff C.property
  rw [measureReal_def,Measure.prod_apply m]
  exact integral_toReal (measurable_measure_prodMk_left m).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)

end CutOverlaps.History.Junction.Rotor
end

/-! Apply the one-class lemma directly in the pseudometric of measurable group fibres. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

open Bridge

variable [IsProbabilityMeasure ν]

theorem deterministic_sets (p : Law A) (tr : CommonStates.Readout.Trivial p.pair)
    (B C : ℕ → Event A K)
    (before : ∀ n x, fibre ν (B n) (leftPad (past x)) = fibre ν (B n) x)
    (after : ∀ n x, fibre ν (C n) (rightPad (future x)) = fibre ν (C n) x)
    (same : ∀ᵐ x ∂p.μ, Close (fun n => fibre ν (B n) x) (fun n => fibre ν (C n) x)) :
    ∃ D : ℕ → MeasuredSets ν, ∀ᵐ x ∂p.μ, Close D (fun n => fibre ν (C n) x) := by
  let u := fun a : Stream A => fun n => fibre ν (B n) (leftPad a)
  let v := fun b : Stream A => fun n => fibre ν (C n) (rightPad b)
  have m (n : ℕ) : Measurable fun z : Stream A × Stream A => dist (u z.1 n) (v z.2 n) :=
    distance_m (B n) (C n) (leftPad_m.comp measurable_fst) (rightPad_m.comp measurable_snd)
  have l (x : Path A) : u (past x) = fun n => fibre ν (B n) x := funext fun n => before n x
  have r (x : Path A) : v (future x) = fun n => fibre ν (C n) x := funext fun n => after n x
  have full : ∀ᵐ z ∂p.pair, Close (u z.1) (v z.2) := by
    apply (ae_map_iff (CommonStates.Process.m_cut 0).aemeasurable
      (measurableSet_tendsto _ m)).mpr
    filter_upwards [same] with x hx
    change Close (u (past x)) (v (future x))
    rwa [l,r]
  obtain ⟨a,ha⟩ := rigid p.domination tr m
    (fun a n => distance_m (B n) (B n) measurable_const leftPad_m) full
  refine ⟨u a,?_⟩
  have h := ae_of_ae_map (CommonStates.Process.m_cut 0).aemeasurable
    (ae_of_ae_map measurable_snd.aemeasurable ha)
  filter_upwards [h] with x hx
  change Close (u a) (v (future x)) at hx
  rwa [r] at hx

end CutOverlaps.History.Junction.Rotor
end

/-! Summable product errors give almost sure convergence of the distances of individual fibres. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable [IsProbabilityMeasure ν]

theorem fibre_int (p : Law A) (B C : Event A K) :
    Integrable (fun x => dist (fibre ν B x) (fibre ν C x)) p.μ :=
  (integrable_const (1:ℝ)).mono_nonneg
    (distance_m B C measurable_id measurable_id).aestronglyMeasurable
    (ae_of_all _ fun _ => dist_nonneg) (ae_of_all _ fun _ => distance_le _ _)

def target (j : ℕ) := Bridge.scale j ^ 2 * Bridge.scale j

theorem target_pos (j : ℕ) : 0 < target j :=
  mul_pos (pow_pos (Bridge.scale_pos j) _) (Bridge.scale_pos j)

theorem speedy (B C : ℕ → Event A K)
    (small : ∀ j, (p.μ.prod ν).real ((B j).val ∆ (C j).val) ≤ target j) :
    ∀ᵐ x ∂p.μ, Bridge.Close (fun j => fibre ν (B j) x) (fun j => fibre ν (C j) x) := by
  let d := fun j x => dist (fibre ν (B j) x) (fibre ν (C j) x)
  have m (j : ℕ) : Measurable (d j) := distance_m (B j) (C j) measurable_id measurable_id
  have i (j) : Integrable (d j) p.μ := fibre_int p _ _
  have le (j x) : d j x ^ 2 ≤ d j x := by
    rw [pow_two]
    exact mul_le_of_le_one_right dist_nonneg (distance_le _ _)
  have it (j) : Integrable (fun x => d j x ^ 2) p.μ :=
    (i j).mono_nonneg ((m j).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (le j))
  refine Bridge.fast p.μ d m (fun _ _ => dist_nonneg) it ?_ (fun _ => id)
    (fun _ => MeasurePreserving.id _)
  intro j
  exact (integral_mono (it j) (i j) (le j)).trans ((average _ _ p).trans_le (small j))

end CutOverlaps.History.Junction.Rotor
end

/-! A finite number of initial indices is irrelevant. Later cuts have both the early and the late descriptions. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

open scoped symmDiff
variable {A K : Type*} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable {B C : Set (Path A × K)} {T D : Set K}

variable [MeasurableSpace A] [MeasurableSpace K] {p : Law A} {ν : Measure K}

variable [IsProbabilityMeasure ν]

theorem delayed (p : Law A) (tr : CommonStates.Readout.Trivial p.pair)
    (B C : ℕ → Event A K) (i : ℕ)
    (before : ∀ j ≥ i, ∀ x, fibre ν (B j) (Bridge.leftPad (past x)) = fibre ν (B j) x)
    (after : ∀ j x, fibre ν (C j) (Bridge.rightPad (future x)) = fibre ν (C j) x)
    (small : ∀ j ≥ i, (p.μ.prod ν).real ((B j).val ∆ (C j).val) ≤ target j) :
    ∃ D : ℕ → MeasuredSets ν, ∀ᵐ x ∂p.μ, Bridge.Close D (fun j => fibre ν (C j) x) := by
  let W : Event A K := ⟨∅,MeasurableSet.empty⟩
  let b := fun j => if i ≤ j then B j else W
  let c := fun j => if i ≤ j then C j else W
  have e (j x) : fibre ν (b j) (Bridge.leftPad (past x)) = fibre ν (b j) x := by
    unfold b
    split
    · exact before _ ‹_› _
    rfl
  have f (j x) : fibre ν (c j) (Bridge.rightPad (future x)) = fibre ν (c j) x := by
    unfold c
    split
    · exact after _ _
    rfl
  have u (j) : (p.μ.prod ν).real ((b j).val ∆ (c j).val) ≤ target j := by
    by_cases l : i ≤ j
    · simpa only [b,c,if_pos l] using small j l
    simp [b,c,l,(target_pos j).le]
  obtain ⟨D,m⟩ := deterministic_sets p tr b c e f (speedy _ _ u)
  refine ⟨D,m.mono fun x hx => ?_⟩
  refine Tendsto.congr' ?_ hx
  filter_upwards [eventually_ge_atTop i] with j h
  simp only [c,if_pos h]

end CutOverlaps.History.Junction.Rotor
end

/-! Undoing at the cut makes a bounded window a pure past reader. Every later observation is a pure future reader. -/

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

abbrev EndEvent (A K : Type*) [MeasurableSpace A] [MeasurableSpace K] :=
  {D : Set (Stream A × K) // MeasurableSet D}

def late (U : A → K) (n : ℕ) (D : EndEvent A K) : Event A K :=
  ⟨view U n ⁻¹' D.val, view_m U n D.property⟩

theorem late_add (U : A → K) (n m : ℕ) (D : EndEvent A K) :
    late U (n+m) D = pull (late U m D) (step_m U n) := by
  apply Subtype.ext
  ext z
  change view U (n+m) z ∈ D.val ↔ view U m (step U n z) ∈ D.val
  rw [view_add]

theorem late_reads (ν : Measure K) (U : A → K) (i : ℕ) (D : EndEvent A K) (x : Path A) :
    fibre ν (late U i D) (Bridge.rightPad (future x)) = fibre ν (late U i D) x := by
  apply SetLike.ext
  intro g
  change view U i (Bridge.rightPad (future x),g) ∈ D.val ↔ view U i (x,g) ∈ D.val
  rw [same_view _ _ (future_pad _) g]

theorem early_reads (ν : Measure K) (U : A → K) (B : Event A K)
    (w : Window m B.val) (le : m ≤ n) (x : Path A) :
    fibre ν (pull B (undo_m U n)) (Bridge.leftPad (past x)) =
      fibre ν (pull B (undo_m U n)) x := by
  let y := Bridge.leftPad (past x)
  let f := shift (-(n:ℤ)) (A:=A)
  have h (k : ℤ) (l : k < n) : f y k = f x k :=
    Bridge.leftPad_past x _ (by omega)
  have a : chunk n (f y) = chunk n (f x) := by
    exact congrArg List.ofFn (funext fun i => h _ (by omega))
  have b : R U n (f y) = R U n (f x) := by rw [R,R,a]
  apply SetLike.ext
  intro g
  change (f y,g * (R U n (f y))⁻¹) ∈ B.val ↔ (f x,g * (R U n (f x))⁻¹) ∈ B.val
  rw [b]
  exact w _ _ (fun k _ l => h k (by omega)) _

end CutOverlaps.History.Junction.Rotor
end

/-! Comparing a past window to tail data at any intermediate cut preserves the product error. -/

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

theorem cost_move (p : Law A) (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (U : A → K) (m : ℕ) (W D : Event A K) :
    (p.μ.prod ν).real ((pull W (undo_m U m)).val ∆ D.val) =
      (p.μ.prod ν).real (W.val ∆ (pull D (step_m U m)).val) := by
  have a : step U m ⁻¹' (pull W (undo_m U m)).val = W.val := by
    ext z
    change undo U m (step U m z) ∈ W.val ↔ z ∈ W.val
    rw [undo_step]
  have b := ((pull W (undo_m U m)).property.symmDiff D.property)
  rw [measureReal_def,←(moves U p ν m).measure_preimage b.nullMeasurableSet,preimage_symmDiff,a]
  rfl

theorem cost_early_late {W B : Event A K} {D : EndEvent A K}
    (eq : B.val =ᵐ[p.μ.prod ν] (late U n D).val) (sum : m+i = n) :
    (p.μ.prod ν).real ((pull W (undo_m U m)).val ∆ (late U i D).val) =
      (p.μ.prod ν).real (W.val ∆ B.val) := by
  rw [cost_move,←late_add,sum,measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal
    (measure_congr (ae_eq_set_symmDiff EventuallyEq.rfl eq.symm))

end CutOverlaps.History.Junction.Rotor
end

/-! At every fixed offset from a sequence of remote cuts, the group fibres of the future readings become asymptotically deterministic. -/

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

structure Tracks (p : Law A) (ν : Measure K) [IsProbabilityMeasure ν]
    (U : A → K) (B : Event A K) where
  n : ℕ → ℕ
  E : ℕ → EndEvent A K
  H : ℕ → ℕ → MeasuredSets ν
  reads : ∀ j, B.val =ᵐ[p.μ.prod ν] (late U (n j) (E j)).val
  tracks : ∀ i, ∀ᵐ x ∂p.μ, Bridge.Close (H i) (fun j => fibre ν (late U i (E j)) x)

theorem capture (tr : CommonStates.Readout.Trivial p.pair)
    {B : Event A K} (b : Tail p ν U B.val) : Nonempty (Tracks p ν U B) := by
  choose r W win small using fun j => approx (p.μ.prod ν) B (target_pos j)
  let n := fun j => r j + j
  choose d md eq using fun j => b (n j)
  let E := fun j => (⟨d j,md j⟩ : EndEvent A K)
  have eq' (j : ℕ) : B.val =ᵐ[p.μ.prod ν] (late U (n j) (E j)).val := eq j
  have result (i : ℕ) : ∃ D : ℕ → MeasuredSets ν, ∀ᵐ x ∂p.μ,
      Bridge.Close D (fun j => fibre ν (late U i (E j)) x) := by
    refine delayed p tr (fun j => pull (W j) (undo_m U (n j-i)))
      (fun j => late U i (E j)) i ?_ (fun j => late_reads ν U i _) ?_
    · intro j l
      exact early_reads ν U _ (win j) (by unfold n; omega)
    intro j l
    rw [cost_early_late (eq' j) (by unfold n; omega)]
    exact small j
  choose H track using result
  exact ⟨n,E,H,eq',track⟩

end CutOverlaps.History.Junction.Rotor
end

/-! Right multiplication on the Haar coordinate acts isometrically on measurable sets, with products in chronological order. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

def rot (g : K) (T : MeasuredSets ν) : MeasuredSets ν :=
  ⟨(· * g) ⁻¹' (T : Set K),T.2.preimage (measurable_id.mul measurable_const)⟩

@[simp] theorem rot_one (T : MeasuredSets ν) : rot 1 T = T := by
  apply SetLike.ext
  intro h
  change h * 1 ∈ T ↔ h ∈ T
  rw [mul_one]

theorem rot_mul (g k : K) (T : MeasuredSets ν) : rot g (rot k T) = rot (g*k) T := by
  apply SetLike.ext
  intro h
  change h*g*k ∈ T ↔ h*(g*k) ∈ T
  rw [mul_assoc]

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

@[simp] theorem dist_rot (g : K) (T D : MeasuredSets ν) :
    dist (rot g T) (rot g D) = dist T D := by
  letI := right ν
  rw [MeasuredSets.dist_def,MeasuredSets.dist_def]
  have h := (measurePreserving_mul_right ν g).measure_preimage
    (T.2.symmDiff D.2).nullMeasurableSet
  rw [preimage_symmDiff] at h
  exact congrArg ENNReal.toReal h

theorem rotate {u v : ℕ → MeasuredSets ν} (q : Bridge.Close u v) (r : ℕ → K) :
    Bridge.Close (fun j => rot (r j) (u j)) (fun j => rot (r j) (v j)) := by
  simpa only [Bridge.Close,dist_rot] using q

end CutOverlaps.History.Junction.Rotor
end
