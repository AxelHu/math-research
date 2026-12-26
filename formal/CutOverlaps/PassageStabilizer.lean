import CutOverlaps.PassageObservation
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Stationarity at one offset and positive mass of each letter suffice to propagate the deterministic readings through all words. -/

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

omit [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] in
theorem rot_late (ν : Measure K) (U : A → K) (n m : ℕ) (D : EndEvent A K) (x : Path A) :
    rot (R U n x) (fibre ν (late U m D) (shift n x)) = fibre ν (late U (n+m) D) x := by
  rw [late_add]
  rfl

omit [MeasurableSingletonClass A] [Countable A] in
theorem letter {q : Path A → Prop} (e : ∀ᵐ x ∂p.μ, q x)
    (pos : Bridge.AllLetters p) (a : A) : ∃ x, q x ∧ x 0 = a := by
  by_contra ne
  exact pos a (measure_mono_null (fun x hx h => ne ⟨x,h,hx⟩) (ae_iff.mp e))

variable {B : Event A K} (c : Tracks p ν U B)

theorem Tracks.next (pos : Bridge.AllLetters p) (a : A) (i : ℕ) :
    Bridge.Close (fun j => rot (U a) (c.H i j)) (c.H (i+1)) := by
  obtain ⟨x,⟨l,r⟩,eq⟩ := letter
    (((p.moves (1:ℕ)).quasiMeasurePreserving.ae (c.tracks i)).and (c.tracks (1+i))) pos a
  have e : Bridge.Close (fun j => rot (R U 1 x) (c.H i j))
      (fun j => fibre ν (late U (1+i) (c.E j)) x) := by
    simpa only [rot_late] using rotate l (fun _ => R U 1 x)
  simpa only [R_one,eq,Nat.add_comm 1 i] using e.trans r.symm

theorem Tracks.word (pos : Bridge.AllLetters p) (w : List A) :
    Bridge.Close (fun j => rot (w.map U).prod (c.H 0 j)) (c.H w.length) := by
  induction w with
  | nil => simp [Bridge.Close]
  | cons a w ih =>
    have h := (rotate ih (fun _ => U a)).trans (c.next pos a w.length)
    simpa only [List.map_cons,List.prod_cons,List.length_cons,rot_mul] using h

end CutOverlaps.History.Junction.Rotor
end

/-! Average the error at offset zero, then transport it to the original event by stationarity. -/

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

variable {B : Event A K} (c : Tracks p ν U B)

def Tracks.guess (j : ℕ) : Event A K :=
  pull (solid A (c.H 0 j)) (step_m U (c.n j))

theorem Tracks.average_guess (j : ℕ) :
    (p.μ.prod ν).real ((c.guess j).val ∆ B.val) =
      ∫ x, dist (c.H 0 j) (fibre ν (late U 0 (c.E j)) x) ∂p.μ := by
  have a := c.reads j
  have e : late U (c.n j) (c.E j) = pull (late U 0 (c.E j)) (step_m U (c.n j)) :=
    late_add U (c.n j) 0 (c.E j)
  rw [e] at a
  have d := measure_congr (ae_eq_set_symmDiff (ae_eq_refl (c.guess j).val) a)
  have h := (moves U p ν (c.n j)).measure_preimage
    ((solid A (c.H 0 j)).property.symmDiff (late U 0 (c.E j)).property).nullMeasurableSet
  rw [preimage_symmDiff] at h
  exact (congrArg ENNReal.toReal (d.trans h)).trans (average (solid A (c.H 0 j)) (late U 0 (c.E j)) p).symm

theorem Tracks.mean :
    Tendsto (fun j => (p.μ.prod ν).real ((c.guess j).val ∆ B.val)) atTop (𝓝 0) := by
  simp_rw [c.average_guess]
  rw [←integral_zero (μ:=p.μ) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun j => (fibre_int p (solid A (c.H 0 j)) (late U 0 (c.E j))).aestronglyMeasurable)
    (integrable_const _) ?_ (c.tracks 0)
  intro j
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  exact distance_le _ _

end CutOverlaps.History.Junction.Rotor
end

/-! One subsequence of offset-zero approximants works for almost all paths simultaneously. -/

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
variable {B : Event A K} (c : Tracks p ν U B)

theorem Tracks.sample :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᵐ x ∂p.μ,
      Bridge.Close (fun j => rot (R U (c.n (φ j)) x) (c.H 0 (φ j))) (fun _ => fibre ν B x) := by
  have h (k : ℕ) : ∃ j, k ≤ j ∧
      (p.μ.prod ν).real ((c.guess j).val ∆ B.val) < target k :=
    ((eventually_ge_atTop k).and (c.mean.eventually (gt_mem_nhds (target_pos k)))).exists
  choose φ ge sm using h
  refine ⟨φ,tendsto_atTop_mono ge tendsto_id,?_⟩
  exact speedy (p:=p) (ν:=ν) (fun j => c.guess (φ j)) (fun _ => B) (fun j => (sm j).le)

end CutOverlaps.History.Junction.Rotor
end

/-! Continuity of right translation in measure for each fixed Haar-measurable set. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem rot_continuous (T : MeasuredSets ν) : Continuous (fun g => rot g T) := by
  letI := right ν
  let f := fun g : K => (⟨fun s => s*g,continuous_id.mul continuous_const⟩ : C(K,K))
  have c : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.mul continuous_fst)
  have mp (g : K) : MeasurePreserving (f g) ν ν := measurePreserving_mul_right ν g
  refine continuous_iff_continuousAt.mpr fun g => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (c.tendsto g)
    (Eventually.of_forall mp) (mp g) T.2.nullMeasurableSet (measure_ne_top _ _)
  have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at t
  exact t

end CutOverlaps.History.Junction.Rotor
end

/-! A typical fibre makes the deterministic sequence precompact up to null sets. Only the compact group needs a convergent subsequence. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem select {r : ℕ → K} {H : ℕ → MeasuredSets ν} {T : MeasuredSets ν}
    (q : Bridge.Close (fun j => rot (r j) (H j)) (fun _ => T)) :
    ∃ k : K, ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      Bridge.Close (H ∘ ψ) (fun _ => rot k T) := by
  obtain ⟨k,_,ψ,inc,lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun j => (r j)⁻¹) (fun _ => mem_univ _)
  have a : Bridge.Close H (fun j => rot (r j)⁻¹ T) := by
    simpa only [rot_mul,inv_mul_cancel,rot_one] using rotate q (fun j => (r j)⁻¹)
  have b : Bridge.Close (H ∘ ψ) (fun j => rot (r (ψ j))⁻¹ T) := a.comp inc.tendsto_atTop
  have h : Bridge.Close (fun j => rot (r (ψ j))⁻¹ T) (fun _ => rot k T) :=
    tendsto_iff_dist_tendsto_zero.mp (((rot_continuous T).tendsto k).comp lim)
  exact ⟨k,ψ,inc.tendsto_atTop,b.trans h⟩

end CutOverlaps.History.Junction.Rotor
end

/-! Each limit ignores the choice of equal-length word, including words outside the symbolic support. -/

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

def SameLength (U : A → K) (T : MeasuredSets ν) :=
  ∀ w v : List A, w.length = v.length →
    dist (rot (w.map U).prod T) (rot (v.map U).prod T) = 0

theorem close_const {D : Type*} [PseudoMetricSpace D] {s t : D}
    (q : Bridge.Close (fun _ => s) (fun _ => t)) : dist s t = 0 :=
  tendsto_nhds_unique tendsto_const_nhds q

variable {B : Event A K} (c : Tracks p ν U B)

theorem Tracks.equal (pos : Bridge.AllLetters p) {φ : ℕ → ℕ} (l : Tendsto φ atTop atTop)
    {T : MeasuredSets ν} (conv : Bridge.Close (c.H 0 ∘ φ) (fun _ => T)) :
    SameLength U T := by
  have r (w : List A) : Bridge.Close (fun _ => rot (w.map U).prod T) (c.H w.length ∘ φ) := by
    have a := rotate conv.symm (fun _ => (w.map U).prod)
    exact a.trans ((c.word pos w).comp l)
  intro w v e
  have h := r w
  rw [e] at h
  exact close_const (h.trans (r v).symm)

end CutOverlaps.History.Junction.Rotor
end

/-! Reconstruction uses the same sequence of word lengths on all paths. Equality of translates in each degree removes the remaining path dependence. -/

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

omit [CompactSpace K] [ν.IsHaarMeasure] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] in
theorem SameLength.paths {T : MeasuredSets ν} (h : SameLength U T)
    (n : ℕ → ℕ) (x y : Path A) :
    Bridge.Close (fun j => rot (R U (n j) x) T) (fun j => rot (R U (n j) y) T) := by
  have l (j) : dist (rot (R U (n j) x) T) (rot (R U (n j) y) T) = 0 :=
    h (chunk (n j) x) (chunk (n j) y) (by simp [chunk])
  simp only [Bridge.Close,l,tendsto_const_nhds]

variable {B : Event A K} (c : Tracks p ν U B)

include c in
theorem Tracks.blind (pos : Bridge.AllLetters p) :
    ∃ T : MeasuredSets ν, SameLength U T ∧ ∃ k : K,
      ∀ᵐ x ∂p.μ, dist (fibre ν B x) (rot k T) = 0 := by
  obtain ⟨φ,hφ,app⟩ := c.sample
  obtain ⟨y,hy⟩ := app.exists
  obtain ⟨g,ψ,hψ,conv⟩ := select hy
  let T := rot g (fibre ν B y)
  have same := c.equal pos (hφ.comp hψ) conv
  let n := fun j => c.n (φ (ψ j))
  have rep : ∀ᵐ x ∂p.μ,
      Bridge.Close (fun j => rot (R U (n j) x) T) (fun _ => fibre ν B x) := by
    filter_upwards [app] with x hx
    exact (rotate conv.symm (fun j => R U (n j) x)).trans (hx.comp hψ)
  have ref : Bridge.Close (fun j => rot (R U (n j) y) T) (fun _ => fibre ν B y) :=
    (rotate conv.symm (fun j => R U (n j) y)).trans (hy.comp hψ)
  refine ⟨T,same,g⁻¹,?_⟩
  filter_upwards [rep] with x hx
  have z := close_const ((hx.symm.trans (same.paths n x y)).trans ref)
  simpa only [T,rot_mul,inv_mul_cancel,rot_one] using z

end CutOverlaps.History.Junction.Rotor
end

/-! The subgroup fixing a single Haar-measurable set modulo null sets is closed. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [BorelSpace K] [CompactSpace K] [ν.IsHaarMeasure] in
theorem zero_trans {T D E : MeasuredSets ν} (h : dist T D = 0) (g : dist D E = 0) :
    dist T E = 0 :=
  le_antisymm ((dist_triangle T D E).trans_eq (by rw [h,g,zero_add])) dist_nonneg

def stab (T : MeasuredSets ν) : Subgroup K where
  carrier := {g | dist (rot g T) T = 0}
  one_mem' := by simp
  mul_mem' := by
    intro x y a b
    change dist (rot y T) T = 0 at b
    change dist (rot (x*y) T) T = 0
    rw [←rot_mul]
    exact zero_trans (by rw [dist_rot,b]) a
  inv_mem' := by
    intro x a
    change dist (rot x T) T = 0 at a
    change dist (rot x⁻¹ T) T = 0
    rw [←dist_rot x,rot_mul,mul_inv_cancel,rot_one,dist_comm,a]

theorem stab_closed (T : MeasuredSets ν) : IsClosed (stab T : Set K) :=
  isClosed_eq ((rot_continuous T).dist continuous_const) continuous_const

theorem inv_mul_stab {T : MeasuredSets ν} (e : dist (rot g T) (rot k T) = 0) :
    g⁻¹*k ∈ stab T := by
  change dist (rot (g⁻¹*k) T) T = 0
  rw [←dist_rot g,rot_mul,mul_inv_cancel_left,dist_comm,e]

end CutOverlaps.History.Junction.Rotor
end

/-! The positive words are dense in the generated compact group. Appending a common positive suffix yields the conjugates required for the normal closure. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

theorem dense_words (gen : Dense (Subgroup.closure (range U) : Set K)) :
    Dense (range fun w : List A => (w.map U).prod) := by
  refine (dense_submonoidClosure_iff_subgroupClosure.mpr gen).mono ?_
  intro x h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨[a],by simp⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ a b =>
    obtain ⟨v,rfl⟩ := a
    obtain ⟨w,rfl⟩ := b
    exact ⟨v++w,by simp⟩

theorem normal_le {H : Subgroup K} (cl : IsClosed (H : Set K))
    (gen : Dense (Subgroup.closure (range U) : Set K))
    (h : ∀ a b : A, ∀ w : List A, ((U a)*(w.map U).prod)⁻¹ * (U b*(w.map U).prod) ∈ H) :
    N U ≤ H := by
  refine Subgroup.topologicalClosure_minimal _ ?_ cl
  apply (Subgroup.closure_le H).mpr
  intro x hx
  obtain ⟨_,⟨⟨a,b⟩,rfl⟩,z⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨k,rfl⟩ := isConj_iff.mp z
  let f := fun g => (U b*g)⁻¹*(U a*g)
  have c : Continuous f := by unfold f; fun_prop
  have u : range (fun w : List A => (w.map U).prod) ⊆ f ⁻¹' (H : Set K) := by
    rintro _ ⟨w,rfl⟩
    exact h b a w
  have e : f ((k*U a)⁻¹) = k * (U a * (U b)⁻¹) * k⁻¹ := by unfold f; group
  change k * (U a * (U b)⁻¹) * k⁻¹ ∈ H
  rw [←e]
  exact closure_minimal u (cl.preimage c) (dense_words gen _)

end CutOverlaps.History.Junction.Rotor
end

/-! An equal-length limit and every one of its translates are invariant under the closed normal subgroup of differences. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem SameLength.normal_le_stab {T : MeasuredSets ν} (h : SameLength U T)
    (gen : Dense (Subgroup.closure (range U) : Set K)) : N U ≤ stab T := by
  apply normal_le (stab_closed T) gen
  intro a b v
  exact inv_mul_stab (h (a::v) (b::v) rfl)

theorem stab_translate {T : MeasuredSets ν} (k : K) (h : N U ≤ stab T) :
    N U ≤ stab (rot k T) := by
  intro g hg
  have m : k⁻¹*g*k ∈ N U := (normal U).conj_mem' g hg k
  have z : dist (rot (k⁻¹*g*k) T) T = 0 := h m
  change dist (rot g (rot k T)) (rot k T) = 0
  rw [rot_mul,←dist_rot k⁻¹,rot_mul,rot_mul,inv_mul_cancel,rot_one,←mul_assoc,z]

end CutOverlaps.History.Junction.Rotor
end

/-! Fubini turns pointwise stabilizer membership into simultaneous almost-everywhere invariance along almost every group fibre. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem invariant_fibres {J : Type*} [MeasurableSpace J] (ρ : Measure J) [SFinite ρ]
    {v : J → K} (m : Measurable v) {T : MeasuredSets ν} (h : ∀ j, v j ∈ stab T) :
    ∀ᵐ g ∂ν, ∀ᵐ j ∂ρ, g*v j ∈ T ↔ g ∈ T := by
  have q : MeasurableSet {z : K × J | z.1*v z.2 ∈ T ↔ z.1 ∈ T} :=
    MeasurableSet.iff (T.2.preimage (measurable_fst.mul (m.comp measurable_snd)))
      (T.2.preimage measurable_fst)
  apply (Measure.ae_ae_comm (p:=fun g j => g*v j ∈ T ↔ g ∈ T) q).mpr
  refine ae_of_all _ fun j => ?_
  exact ((distance_zero (rot (v j) T) T).mp (h j)).mono fun g e => Iff.of_eq e

theorem fibre_volume {J : Type*} [MeasurableSpace J] (ρ : Measure J)
    [IsProbabilityMeasure ρ] {v : J → K} (m : Measurable v) {T : MeasuredSets ν}
    (h : ∀ j, v j ∈ stab T) :
    (T : Set K) =ᵐ[ν] {g : K | 0 < ρ {j | g*v j ∈ T}} := by
  filter_upwards [invariant_fibres ρ m h] with g hg
  have a : {j | g*v j ∈ T} =ᵐ[ρ] {j | g ∈ T} := hg.mono fun _ e => propext e
  change (g ∈ T) = (0 < ρ {j | g*v j ∈ T})
  rw [measure_congr a]
  by_cases l : g ∈ T <;> simp [l]

end CutOverlaps.History.Junction.Rotor
end

/-! Averaging the indicator over the compact normal subgroup yields an exactly saturated Borel representative. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] {U : A → K} {n m i j : ℕ}
variable {x y : Path A} {g k l : K}

variable [TopologicalSpace K] [IsTopologicalGroup K]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable {ν : Measure K}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

open TopologicalSpace

theorem saturated_version {T : MeasuredSets ν} (h : N U ≤ stab T) :
    ∃ D : Set K, MeasurableSet D ∧ Saturated U D ∧ (T : Set K) =ᵐ[ν] D := by
  letI : CompactSpace (N U) := isCompact_iff_compactSpace.mp (closed U).isCompact
  let ρ := Measure.haarMeasure
    (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts (N U))
  letI : IsProbabilityMeasure ρ := ⟨Measure.haarMeasure_self⟩
  let s := fun g : K => {j : N U | g*(j:K) ∈ T}
  have m : MeasurableSet {z : K × N U | z.1*(z.2:K) ∈ T} :=
    T.2.preimage (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd))
  have f : Measurable (fun g => ρ (s g)) := measurable_measure_prodMk_left m
  have b : ∀ j : N U, (j:K) ∈ stab T := fun j => h j.property
  refine ⟨{g | 0 < ρ (s g)},measurableSet_lt measurable_const f,?_,
    fibre_volume ρ measurable_subtype_coe b⟩
  intro g k hk
  let a : N U := ⟨k,hk⟩
  have e : s (g*k) = (a*·) ⁻¹' s g := by
    ext z
    change g*k*(z:K) ∈ T ↔ g*(k*(z:K)) ∈ T
    rw [mul_assoc]
  have z : MeasurableSet (s g) :=
    T.2.preimage (measurable_const.mul measurable_subtype_coe)
  change 0 < ρ (s (g*k)) ↔ 0 < ρ (s g)
  rw [e,(measurePreserving_mul_left ρ a).measure_preimage z.nullMeasurableSet]

end CutOverlaps.History.Junction.Rotor
end

/-! Join the common fibre description into an almost-everywhere identity of events on the skew product. -/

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

theorem joined {B : Event A K} {T : Set K} (m : MeasurableSet T)
    (h : ∀ᵐ x ∂p.μ, (fibre ν B x : Set K) =ᵐ[ν] T) :
    B.val =ᵐ[p.μ.prod ν] Prod.snd ⁻¹' T := by
  have a : MeasurableSet {z : Path A × K | z ∈ B.val ↔ z.2 ∈ T} :=
    MeasurableSet.iff B.property (measurable_snd m)
  have b : ∀ᵐ z ∂p.μ.prod ν, z ∈ B.val ↔ z.2 ∈ T :=
    (Measure.ae_prod_iff_ae_ae a).mpr
      (h.mono fun _ hx => hx.mono fun _ e => Iff.of_eq e)
  exact b.mono fun _ e => propext e

omit [IsProbabilityMeasure ν] in
theorem Tail.version {U : A → K} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [SecondCountableTopology K] [BorelSpace K] [MeasurableSingletonClass A] [Countable A]
    (b : Tail p ν U B) :
    ∃ C : Event A K, B =ᵐ[p.μ.prod ν] C.val ∧ Tail p ν U C.val := by
  obtain ⟨D,m,e⟩ := b 0
  refine ⟨late U 0 ⟨D,m⟩,e,?_⟩
  intro i
  obtain ⟨V,n,g⟩ := b i
  exact ⟨V,n,e.symm.trans g⟩

end CutOverlaps.History.Junction.Rotor
end

/-! Each event in every completed future field has a Borel representative determined by the initial group coordinate modulo differences. -/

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

theorem Tail.only (b : Tail p ν U B) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K)) :
    ∃ T : Set K, MeasurableSet T ∧ Saturated U T ∧ B =ᵐ[p.μ.prod ν] Prod.snd ⁻¹' T := by
  obtain ⟨C,e,q⟩ := b.version
  obtain ⟨c⟩ := capture tr q
  obtain ⟨T,h,k,st⟩ := c.blind pos
  have n := stab_translate k (h.normal_le_stab gen)
  obtain ⟨D,md,sd,eq⟩ := saturated_version n
  refine ⟨D,md,sd,e.trans (joined md ?_)⟩
  exact st.mono fun _ s => ((distance_zero _ _).mp s).trans eq

end CutOverlaps.History.Junction.Rotor
end

/-! The ratio of two realized products of the same length lies in the difference subgroup. This recovers every saturated event from every observation. -/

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

omit [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem product_ratio (U : A → K) (x y : Path A) (n : ℕ) :
    R U n x * (R U n y)⁻¹ ∈ N U := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := shift n x 0
    let b := shift n y 0
    have d : U a * (U b)⁻¹ ∈ N U :=
      Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure (s:=differences U) ⟨(a,b),rfl⟩)
    have q := (N U).mul_mem ((normal U).conj_mem _ d (R U n x)) ih
    rw [R_add,R_add,R_one,R_one]
    change R U n x * U a * (R U n y * U b)⁻¹ ∈ N U
    convert q using 1
    group

omit [MeasurableSingletonClass A] [Countable A] in
theorem recover (m : MeasurableSet T) (s : Saturated U T)
    {ν : Measure K} (e : B =ᵐ[p.μ.prod ν] Prod.snd ⁻¹' T) : Tail p ν U B := by
  obtain ⟨y,_⟩ := (ae_of_all p.μ (fun _ => trivial)).exists
  intro n
  let f := fun z : Stream A × K => z.2 * (R U n y)⁻¹
  refine ⟨f ⁻¹' T,m.preimage (measurable_snd.mul measurable_const),e.trans ?_⟩
  refine ae_of_all _ fun z => propext ?_
  change z.2 ∈ T ↔ z.2 * R U n z.1 * (R U n y)⁻¹ ∈ T
  rw [mul_assoc,s _ _ (product_ratio U z.1 y n)]

end CutOverlaps.History.Junction.Rotor
end

/-! The completed skew-product future tail consists exactly of saturated Borel events in the initial coordinate. -/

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

theorem tail (U : A → K) (p : Law A) (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p)
    (gen : Dense (Subgroup.closure (range U) : Set K)) (B : Set (Path A × K)) :
    Tail p ν U B ↔ ∃ T : Set K, MeasurableSet T ∧ Saturated U T ∧
      B =ᵐ[p.μ.prod ν] Prod.snd ⁻¹' T := by
  constructor
  · exact fun b => b.only tr pos gen
  rintro ⟨T,m,s,e⟩
  exact recover m s e

end CutOverlaps.History.Junction.Rotor
end
