import CutOverlaps.JunctionOccupancy

/-! Arbitrary address prefixes preserve the coded range. A finite
word puts every continuation outside any prescribed proper flat. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

def Full (p : Law A) : Prop :=
  ∀ w : List A, p.μ {x | chunk w.length x = w} ≠ 0

def Spans (g : SimInput A E) : Prop := affineSpan ℝ (range g.Y) = ⊤

omit [MeasurableSpace A] in
theorem insert_point (g : SimInput A E) (w : List A) (x : Path A) :
    points g.f w (g.Y x) ∈ range g.Y := by
  induction w with
  | nil => exact ⟨x,rfl⟩
  | cons a w ih =>
    obtain ⟨z,hz⟩ := ih
    let y : Path A := fun i => if i = 0 then a else z (i-1)
    have e : future (shift 1 y) = future z := by
      funext i
      rw [future_at,future_at]
      simp [shift,y,show (i:ℤ)+1 ≠ 0 by omega]
    refine ⟨y,?_⟩
    rw [g.coded y,show y 0 = a by simp [y],g.causal _ _ e,hz]
    rfl

omit [MeasurableSpace A] in
theorem avoids (a : Spans g) (l : L ≠ ⊤) :
    ∃ w : List A, ∀ y : Path A, points g.f w (g.Y y) ∉ L := by
  have ex : ∃ x : Path A, g.Y x ∉ L := by
    by_contra! h
    exact l (top_unique (a ▸ affineSpan_le.mpr (range_subset_iff.mpr h) :
      (⊤ : AffineSubspace ℝ E) ≤ L))
  obtain ⟨x,hx⟩ := ex
  obtain ⟨ε,pe,ok⟩ := Metric.isOpen_iff.mp L.closed_of_finiteDimensional.isOpen_compl
    _ (show g.Y x ∈ (L:Set E)ᶜ from hx)
  obtain ⟨q,R,pq,lq,_,b,_⟩ := g.contraction
  obtain ⟨B,_,bd⟩ := g.bounded
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one pq.le lq).mul_const (2*B)
  rw [zero_mul] at t
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds pe)).exists
  refine ⟨chunk n x,fun y => ok (Metric.mem_ball.mpr ?_)⟩
  rw [g.coded.iterate x n,g.word_dist]
  have u := g.factor_bound pq b (chunk n x)
  rw [length_chunk] at u
  have d := (dist_le_norm_add_norm (g.Y y) (g.Y (shift n x))).trans
    ((add_le_add (bd _) (bd _)).trans_eq (two_mul B).symm)
  exact (mul_le_mul u d dist_nonneg (pow_nonneg pq.le _)).trans_lt hn

end Cost

end CutOverlaps.History.Junction
end

/-! A full affine code cannot be covered by finitely many proper
state flats. A single subcylinder simultaneously avoids all of them. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

omit [MeasurableSpace A] [Fintype A] [Nonempty A] [FiniteDimensional ℝ E] in
theorem flats_top (f : A → E ≃ᵃ[ℝ] E) (w : List A) : flats f w ⊤ = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := (points f w).surjective x
  exact (acts f w).mpr (AffineSubspace.mem_top _ _ _)

omit [MeasurableSpace A] in
theorem avoids_all (a : Spans g) {I : Set ℕ} (fin : I.Finite)
    (F : ℕ → AffineSubspace ℝ E) (l : ∀ i ∈ I, F i ≠ ⊤) :
    ∃ w : List A, ∀ y : Path A, ∀ i ∈ I, points g.f w (g.Y y) ∉ F i := by
  induction I,fin using Set.Finite.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i I _ _ ih =>
    obtain ⟨w,avoid⟩ := ih (fun j hj => l _ (mem_insert_of_mem _ hj))
    have h : (flats g.f w).symm (F i) ≠ ⊤ := by
      intro e
      have q := congrArg (flats g.f w) e
      rw [Equiv.apply_symm_apply,flats_top] at q
      exact l i (mem_insert i I) q
    obtain ⟨u,good⟩ := avoids a h
    refine ⟨w ++ u,fun y j hj => ?_⟩
    change points g.f (w ++ u) _ ∉ _
    rw [points,move_append]
    change points g.f w (points g.f u (g.Y y)) ∉ _
    rcases mem_insert_iff.mp hj with rfl | e
    · have r := mt (acts g.f w (z:=points g.f u (g.Y y))
        (L:=(flats g.f w).symm (F j))).mp (good y)
      rwa [Equiv.apply_symm_apply] at r
    obtain ⟨z,hz⟩ := insert_point g u y
    rw [←hz]
    exact avoid z j e

end Cost

end CutOverlaps.History.Junction
end

/-! Every active state has the full ambient affine carrier. The
argument uses only actual positive routes in the state process. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

theorem one_room (h : Full p) (a : Spans g) (fin : p.active.Finite) :
    ∃ s ∈ p.active, p.room g.Y s = ⊤ := by
  by_contra! bad
  obtain ⟨w,avoid⟩ := avoids_all a fin (p.room g.Y) bad
  have live : ∀ᵐ x ∂p.μ, g.Y x ∈ p.room g.Y (p.state x) := by
    have ae : ∀ᵐ x ∂p.μ, ∀ i : ℕ, p.state x = i → g.Y x ∈ p.room g.Y i :=
      ae_all_iff.mpr (fun i => p.room_carries g.system.measurable i)
    exact ae.mono fun _ ok => ok _ rfl
  obtain ⟨x,e,i,m⟩ := p.witness (h w) (p.active_ae.and live)
  have eq : chunk w.length x = w := e
  rw [g.coded.iterate x w.length,eq] at m
  exact avoid _ _ i m

theorem rooms (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (hs : s ∈ p.active) : p.room g.Y s = ⊤ := by
  obtain ⟨t,ht,e⟩ := one_room h a fin
  obtain ⟨w,r⟩ := p.connected (p.cell_m s) hs ht
  have u : flats g.f w (p.room g.Y t) = p.room g.Y s := (g.system.atlas p).product r
  rw [e,flats_top] at u
  exact u.symm

theorem carrier (h : Full p) (a : Spans g) (fin : p.active.Finite) :
    g.system.carrier p = ⊤ := by
  obtain ⟨s,_,e⟩ := one_room h a fin
  have l := p.room_le (s:=s) g.system.measurable
    ((IntegrableWords.carrier_ae p g.system).mono fun _ hx _ => hx)
  exact top_unique (e ▸ l : (⊤ : AffineSubspace ℝ E) ≤ g.system.carrier p)

end Cost

end CutOverlaps.History.Junction
end

/-! A shortest list of possible initial states for a spelling.
The same states remain possible after every prescribed continuation. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

def starts (p : Law A) (w : List A) :=
  {s | p.μ {x | p.state x = s ∧ chunk w.length x = w} ≠ 0}

theorem starts_live (p : Law A) (w : List A) : starts p w ⊆ p.active := by
  intro s hs
  exact fun h => hs (measure_mono_null (fun _ e => e.1) h)

theorem starts_mono (p : Law A) (w u : List A) : starts p (w ++ u) ⊆ starts p w := by
  intro s hs h
  apply hs
  apply measure_mono_null _ h
  intro x hx
  refine ⟨hx.1,?_⟩
  have e := hx.2
  rw [List.length_append,chunk_add] at e
  have a := congrArg (List.take w.length) e
  simpa only [List.take_left' (length_chunk w.length x),List.take_left] using a

theorem starts_any (h : Full p) (w : List A) : (starts p w).Nonempty := by
  have ae : ∀ᵐ x ∂p.μ, ∀ s : ℕ, p.state x = s ∧ chunk w.length x = w → s ∈ starts p w :=
    ae_all_iff.mpr fun s => p.occurs _
  obtain ⟨x,e,hx⟩ := p.witness (h w) ae
  exact ⟨p.state x,hx _ ⟨rfl,e⟩⟩

theorem minimal (h : Full p) (fin : p.active.Finite) :
    ∃ w : List A, ∃ s : ℕ, s ∈ starts p w ∧ ∀ u : List A, s ∈ starts p (w ++ u) := by
  have ex : ∃ k : ℕ, ∃ w : List A, (starts p w).ncard = k := ⟨_,[],rfl⟩
  obtain ⟨w,eq⟩ := Nat.find_spec ex
  obtain ⟨s,hs⟩ := starts_any h w
  refine ⟨w,s,hs,fun u => ?_⟩
  have l : (starts p w).ncard ≤ (starts p (w ++ u)).ncard := by
    rw [eq]
    exact Nat.find_min' ex ⟨w ++ u,rfl⟩
  rwa [Set.eq_of_subset_of_ncard_le (starts_mono p w u) l (fin.subset (starts_live p w))]

end Cost

end CutOverlaps.History.Junction
end

/-! Finite admissibility forces a universal state after a fixed
prefix. We do not concatenate paths of positive mass. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Countable A] {X : Type*} {f : A → X ≃ X} {P : ℕ → X}

theorem endpoints (d : Along p f P) (hs : s ∈ starts p w) :
    ∃ t ∈ p.active, move f w (P t) = P s := by
  obtain ⟨x,⟨i,e⟩,r⟩ := p.witness hs (p.segment w.length)
  rw [i,e] at r
  exact ⟨_,p.route_right r,d.product r⟩

theorem universal (h : Full p) (fin : p.active.Finite) (d : Along p f P) :
    ∃ j ∈ p.active, ∀ v : List A, ∃ t ∈ p.active, move f v (P t) = P j := by
  obtain ⟨w,s,hs,all⟩ := minimal h fin
  obtain ⟨j,hj,first⟩ := endpoints d hs
  refine ⟨j,hj,fun v => ?_⟩
  obtain ⟨t,ht,e⟩ := endpoints d (all v)
  rw [move_append,←first] at e
  exact ⟨t,ht,(move f w).injective e⟩

theorem all_inverse (h : Full p) (fin : p.active.Finite) (d : Along p f P)
    (v : List A) (hs : s ∈ p.active) : ∃ t ∈ p.active, move f v (P t) = P s := by
  obtain ⟨j,hj,all⟩ := universal h fin d
  obtain ⟨u,r⟩ := p.connected (p.cell_m j) hj hs
  obtain ⟨t,ht,e⟩ := all (u ++ v)
  rw [move_append,←d.product r] at e
  exact ⟨t,ht,(move f u).injective e⟩

end Cost

end CutOverlaps.History.Junction
end

/-! Every word permutes the finite table, and the orbit of any
active entry under positive words is the entire table. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Countable A] {X : Type*} {f : A → X ≃ X} {P : ℕ → X}

theorem table (h : Full p) (fin : p.active.Finite) (d : Along p f P) (w : List A) :
    move f w '' (P '' p.active) = P '' p.active := by
  have q := fin.image P
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ (Set.ncard_image_le q) (q.image _)
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨t,ht,e⟩ := all_inverse h fin d w hs
  exact ⟨_,⟨_,ht,rfl⟩,e⟩

theorem table_orbit (h : Full p) (fin : p.active.Finite) (d : Along p f P) (hs : s ∈ p.active) :
    range (fun w => move f w (P s)) = P '' p.active := by
  ext U
  constructor
  · rintro ⟨w,rfl⟩
    rw [←table h fin d w]
    exact ⟨_,⟨_,hs,rfl⟩,rfl⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨w,r⟩ := p.connected (p.cell_m t) ht hs
  exact ⟨w,d.product r⟩

theorem changes (h : Full p) (fin : p.active.Finite) (d : Along p f P)
    (w : List A) (hs : s ∈ p.active) : ∃ t ∈ p.active, move f w (P s) = P t := by
  have m : move f w (P s) ∈ P '' p.active :=
    table_orbit h fin d hs ▸ (mem_range_self w : move f w (P s) ∈ range (fun w => move f w (P s)))
  obtain ⟨t,ht,e⟩ := m
  exact ⟨t,ht,e.symm⟩

end Cost

end CutOverlaps.History.Junction
end

/-! The closure of the generated rotations in operator norm.
Its elements are isometries, so each acts on planes without changing rank. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {R T : E →L[ℝ] E} {r b : E ≃ₗᵢ[ℝ] E}

def op (r : E ≃ₗᵢ[ℝ] E) := r.toContinuousLinearEquiv.toContinuousLinearMap

def generated (g : SimInput A E) := Subgroup.closure (range g.U)

def rotations (g : SimInput A E) : Set (E →L[ℝ] E) :=
  closure (op '' (generated g : Set (E ≃ₗᵢ[ℝ] E)))

omit [MeasurableSpace A] in
theorem includes (e : r ∈ generated g) : op r ∈ rotations g :=
  subset_closure (mem_image_of_mem _ e)

omit [MeasurableSpace A] in
theorem unit_mem (g : SimInput A E) : 1 ∈ rotations g := includes ((generated g).one_mem)

omit [MeasurableSpace A] in
theorem isometry (e : R ∈ rotations g) : Isometry R := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  have c : IsClosed {T : E →L[ℝ] E | dist (T x) (T y) = dist x y} :=
    isClosed_eq ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  refine (closure_minimal ?_ c) e
  rintro _ ⟨u,_,rfl⟩
  exact u.isometry.dist_eq x y

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace A] in
theorem rank_preserved (e : R ∈ rotations g) (V : Submodule ℝ E) :
    finrank ℝ (V.map R.toLinearMap) = finrank ℝ V := by
  have i : Function.Injective R.toLinearMap := (isometry e).injective
  let q := LinearEquiv.ofBijective R.toLinearMap
    ⟨i,(LinearMap.injective_iff_surjective.mp i)⟩
  exact q.finrank_map_eq _

end Cost

end CutOverlaps.History.Junction
end

/-! The map on planes respects multiplication, and the whole
algebraic group acts by permutations of the table. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {R T : E →L[ℝ] E} {r b : E ≃ₗᵢ[ℝ] E}

def act (r : E ≃ₗᵢ[ℝ] E) (V : Submodule ℝ E) := V.map r.toLinearEquiv.toLinearMap

theorem act_one (V : Submodule ℝ E) : act 1 V = V := Submodule.map_id V

theorem act_mul (r b : E ≃ₗᵢ[ℝ] E) (V : Submodule ℝ E) : act (r*b) V = act r (act b V) := by
  unfold act
  rw [←Submodule.map_comp]
  rfl

variable [Countable A] [MeasurableSpace E]

theorem generated_action (h : Full p) (fin : p.active.Finite)
    (P : Family p g.Y g.f) (mem : r ∈ generated g) :
    act r '' (P.val '' p.active) = P.val '' p.active := by
  induction mem using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨a,rfl⟩ := hr
    have eq : act (g.U a) = direction (g.f a) := funext fun _ => (g.rotation ..).symm
    rw [eq]
    exact table h fin P.property.along [a]
  | one => rw [show act (1 : E ≃ₗᵢ[ℝ] E) = id by exact funext act_one,Set.image_id]
  | mul r b _ _ hr hb =>
    rw [show act (r*b) = act r ∘ act b from funext (act_mul r b),Set.image_comp,hb,hr]
  | inv r _ hr =>
    have e := congrArg (fun B => act r⁻¹ '' B) hr
    dsimp only at e
    rw [Set.image_image,show (fun V => act r⁻¹ (act r V)) = id by
      funext V; rw [←act_mul,inv_mul_cancel,act_one,id_eq],Set.image_id] at e
    exact e.symm

end Cost

end CutOverlaps.History.Junction
end

/-! Closed conditions on operators into one target plane.
The equal-rank hypothesis upgrades inclusion to equality. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {R T : E →L[ℝ] E} {r b : E ≃ₗᵢ[ℝ] E}

variable [FiniteDimensional ℝ E] [Countable A] [MeasurableSpace E]

def sends (V W : Submodule ℝ E) : Set (E →L[ℝ] E) :=
  {T | ∀ x ∈ V, T x ∈ W}

omit [MeasurableSpace E] in
theorem closed_sends (V W : Submodule ℝ E) : IsClosed (sends V W) := by
  have e : sends V W = ⋂ x ∈ V, {T : E →L[ℝ] E | T x ∈ W} := by
    ext T
    simp only [sends,mem_setOf,mem_iInter]
  rw [e]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    W.closed_of_finiteDimensional.preimage (continuous_eval_const x)

omit [MeasurableSpace A] [Countable A] [MeasurableSpace E] in
theorem send_iff (e : R ∈ rotations g) (eq : finrank ℝ V = finrank ℝ W) :
    R ∈ sends V W ↔ V.map R.toLinearMap = W := by
  constructor
  · intro r
    refine Submodule.eq_of_le_of_finrank_le ?_ ((rank_preserved e V).trans eq).ge
    rintro _ ⟨x,m,rfl⟩
    exact r x m
  intro r x hx
  rw [←r]
  exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩

theorem finite_targets (h : Full p) (fin : p.active.Finite)
    (P : Family p g.Y g.f) (hs : s ∈ p.active) :
    rotations g ⊆ ⋃ t ∈ p.active, sends (P.val s) (P.val t) := by
  refine closure_minimal ?_ (fin.isClosed_biUnion (fun _ _ => closed_sends _ _))
  rintro _ ⟨r,e,rfl⟩
  have m := mem_image_of_mem (act r) (mem_image_of_mem P.val hs)
  rw [generated_action h fin P e] at m
  obtain ⟨t,ht,eq⟩ := m
  exact mem_iUnion₂.mpr ⟨_,ht,(send_iff (includes e) (P.property.constant_rank hs ht)).mpr
    eq.symm⟩

end Cost

end CutOverlaps.History.Junction
end

/-! Every plane in the table is reached by a genuine product,
and taking operator limits contributes no additional plane. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {R T : E →L[ℝ] E} {r b : E ≃ₗᵢ[ℝ] E}

variable [FiniteDimensional ℝ E] [Countable A] [MeasurableSpace E]

omit [MeasurableSpace A] [FiniteDimensional ℝ E] [Countable A] [MeasurableSpace E] in
theorem word_action (g : SimInput A E) (w : List A) (V : Submodule ℝ E) :
    ∃ r ∈ generated g, act r V = planes g.f w V := by
  induction w with
  | nil => exact ⟨1,(generated g).one_mem,act_one V⟩
  | cons a w ih =>
    obtain ⟨r,hr,e⟩ := ih
    refine ⟨g.U a * r,(generated g).mul_mem (Subgroup.subset_closure (mem_range_self a)) hr,?_⟩
    rw [act_mul,e]
    exact (g.rotation ..).symm

theorem orbit (h : Full p) (fin : p.active.Finite)
    (P : Family p g.Y g.f) (hs : s ∈ p.active) :
    (fun R : E →L[ℝ] E => (P.val s).map R.toLinearMap) '' rotations g = P.val '' p.active := by
  ext V
  constructor
  · rintro ⟨R,e,rfl⟩
    obtain ⟨t,ht,b⟩ := mem_iUnion₂.mp (finite_targets h fin P hs e)
    exact ⟨t,ht,((send_iff e (P.property.constant_rank hs ht)).mp b).symm⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨w,r⟩ := p.connected (p.cell_m t) ht hs
  obtain ⟨b,hb,e⟩ := word_action g w (P.val s)
  exact ⟨_,includes hb,e.trans (P.property.along.product r)⟩

end Cost

end CutOverlaps.History.Junction
end

/-! Each connected subset of the rotation group takes a fixed
plane of the table to just one plane of the table. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {R T : E →L[ℝ] E} {r b : E ≃ₗᵢ[ℝ] E}

variable [FiniteDimensional ℝ E] [Countable A] [MeasurableSpace E]

theorem constant_on (h : Full p) (fin : p.active.Finite)
    (P : Family p g.Y g.f) (hs : s ∈ p.active) {K : Set (E →L[ℝ] E)}
    (c : IsPreconnected K) (l : K ⊆ rotations g) (hr : R ∈ K) (ht : T ∈ K) :
    (P.val s).map R.toLinearMap = (P.val s).map T.toLinearMap := by
  let I := {t ∈ p.active | P.val t ≠ (P.val s).map R.toLinearMap}
  let F := ⋃ t ∈ I, sends (P.val s) (P.val t)
  let B := sends (P.val s) ((P.val s).map R.toLinearMap)
  have f : IsClosed F := (fin.subset (show I ⊆ p.active from fun _ i => i.1)).isClosed_biUnion
    (fun _ _ => closed_sends _ _)
  have j := rank_preserved (l hr) (P.val s)
  have avoid (L) (e : L ∈ K) (m : L ∈ F) :
      (P.val s).map L.toLinearMap ≠ (P.val s).map R.toLinearMap := by
    obtain ⟨t,⟨i,n⟩,u⟩ := mem_iUnion₂.mp m
    rw [(send_iff (l e) (P.property.constant_rank hs i)).mp u]
    exact n
  have cover : K ⊆ B ∪ F := by
    intro L e
    obtain ⟨t,i,u⟩ := mem_iUnion₂.mp (finite_targets h fin P hs (l e))
    by_cases d : P.val t = (P.val s).map R.toLinearMap
    · rw [d] at u; exact Or.inl u
    exact Or.inr (mem_iUnion₂.mpr ⟨t,⟨i,d⟩,u⟩)
  have dis : K ∩ (B ∩ F) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun L m => avoid L m.1 m.2.2 ((send_iff (l m.1) j.symm).mp m.2.1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp c B F
      (closed_sends _ _) f cover dis with q | q
  · exact ((send_iff (l ht) j.symm).mp (q ht)).symm
  exact (avoid R hr (q hr) rfl).elim

end Cost

end CutOverlaps.History.Junction
end

/-! Besides the number of common states, even the number of
connected components of the closed rotation group bounds the table. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {R T : E →L[ℝ] E} {r b : E ≃ₗᵢ[ℝ] E}

variable [FiniteDimensional ℝ E] [Countable A] [MeasurableSpace E]

theorem index_bound (h : Full p) (fin : p.active.Finite)
    (P : Family p g.Y g.f) (hs : s ∈ p.active) :
    (P.val '' p.active).encard ≤
      min p.active.encard (connectedComponentIn (rotations g) '' rotations g).encard := by
  refine le_min (encard_image_le _ _) ?_
  have ex : ∀ V ∈ P.val '' p.active, ∃ R ∈ rotations g, (P.val s).map R.toLinearMap = V := by
    rw [←orbit h fin P hs]
    exact fun V e => e
  choose! r mem eq using ex
  let f := fun V => connectedComponentIn (rotations g) (r V)
  refine encard_le_encard_of_injOn (f:=f) (fun V e => mem_image_of_mem _ (mem V e)) ?_
  intro V e W u same
  have m : r W ∈ f V := same.symm ▸ (mem_connectedComponentIn (mem W u) : r W ∈ f W)
  exact (eq V e).symm.trans ((constant_on h fin P hs isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (mem V e)) m).trans (eq W u))

theorem constant_family (h : Full p) (fin : p.active.Finite) (c : IsPreconnected (rotations g))
    (P : Family p g.Y g.f) (hs : s ∈ p.active) (ht : t ∈ p.active) :
    P.val s = P.val t := by
  have m : P.val t ∈ P.val '' p.active := mem_image_of_mem _ ht
  rw [←orbit h fin P hs] at m
  obtain ⟨R,e,k⟩ := m
  exact (act_one _).symm.trans ((constant_on h fin P hs c (Subset.refl _) (unit_mem g) e).trans k)

theorem constant_invariant (h : Full p) (fin : p.active.Finite)
    (c : IsPreconnected (rotations g)) (P : Family p g.Y g.f) (hs : s ∈ p.active) :
    ∀ a, direction (g.f a) (P.val s) = P.val s := by
  intro a
  obtain ⟨t,ht,m⟩ := changes h fin P.property.along [a] hs
  exact m.trans (constant_family h fin c P ht hs)

end Cost

end CutOverlaps.History.Junction
end

/-! The sum and intersection of the table are invariant. The rank
bound uses the number of distinct entries, even when different states agree. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Countable A] [MeasurableSpace E] {S : Similarities A E}

def join (P : Family p S.Y S.f) := sSup (P.val '' p.active)
def meet (P : Family p S.Y S.f) := sInf (P.val '' p.active)

theorem join_stable (h : Full p) (fin : p.active.Finite)
    (P : Family p S.Y S.f) (a : A) : direction (S.f a) (join P) = join P := by
  let e := Submodule.orderIsoMapComap (S.f a).linear
  have m : e '' (P.val '' p.active) = P.val '' p.active := table h fin P.property.along [a]
  exact (e.map_sSup _).trans (sSup_image.symm.trans (congrArg sSup m))

theorem meet_stable (h : Full p) (fin : p.active.Finite)
    (P : Family p S.Y S.f) (a : A) : direction (S.f a) (meet P) = meet P := by
  let e := Submodule.orderIsoMapComap (S.f a).linear
  have m : e '' (P.val '' p.active) = P.val '' p.active := table h fin P.property.along [a]
  exact (e.map_sInf _).trans (sInf_image.symm.trans (congrArg sInf m))

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] in
theorem rank_bound {I : Set (Submodule ℝ E)} (fin : I.Finite)
    (l : ∀ V ∈ I, finrank ℝ V ≤ k) : finrank ℝ (sSup I : Submodule ℝ E) ≤ I.ncard * k := by
  induction I,fin using Set.Finite.induction_on with
  | empty => simp
  | @insert V I no f ih =>
    have a := ih (fun W e => l W (mem_insert_of_mem _ e))
    rw [sSup_insert,ncard_insert_of_notMem no f,add_mul,one_mul,add_comm]
    exact (Submodule.finrank_add_le_finrank_add_finrank V _).trans
      (Nat.add_le_add (l V (mem_insert ..)) a)

theorem join_rank (fin : p.active.Finite) (P : Family p S.Y S.f) (hs : s ∈ p.active) :
    finrank ℝ (join P) ≤ (P.val '' p.active).ncard * finrank ℝ (P.val s) := by
  apply rank_bound (fin.image P.val)
  rintro _ ⟨t,ht,rfl⟩
  exact (P.property.constant_rank ht hs).le

end Cost

end CutOverlaps.History.Junction
end

/-! All constant invariant kernels give compatible families with
unchanged values at every active state. All entropy tests now use maps on E. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

structure Ambient (p : Law A) (S : Similarities A E) : Prop where
  hull : S.carrier p = ⊤
  each : ∀ s ∈ p.active, p.room S.Y s = ⊤

theorem ambient (h : Full p) (a : Spans g) (fin : p.active.Finite) :
    Ambient p g.system := ⟨carrier h a fin, fun _ => rooms h a fin⟩

namespace Ambient

omit [Fintype A] [BorelSpace E] [MeasurableSingletonClass A] [Nonempty A] [FiniteDimensional ℝ E] in
theorem stable (e : Ambient p S) (i : ∀ a, direction (S.f a) V = V) :
    S.stable p V := ⟨by rw [e.hull,AffineSubspace.direction_top]; exact le_top,i⟩

omit [Nonempty A] in
theorem fixed (e : Ambient p S) (i : ∀ a, direction (S.f a) V = V) (hs : s ∈ p.active) :
    (intersection p i).val s = V := by
  rw [intersection_active i hs,e.each s hs,AffineSubspace.direction_top,inf_top_eq]

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem observed (e : Ambient p S) (V : Submodule ℝ E) (n : ℕ) (x y : Path A) :
    S.observable p V n x = S.observable p V n y ↔
      ∀ z : E, points S.f (chunk n x) z - points S.f (chunk n y) z ∈ V := by
  rw [S.observe_eq,e.hull]
  exact ⟨fun r z => r z (AffineSubspace.mem_top ..),fun r z _ => r z⟩

end Ambient

end Cost

end CutOverlaps.History.Junction
end

/-! For a fixed kernel, ordinary entropy lies between the
endpoint-conditioned and unconditional spelling costs, in bits. The
upper bound also applies to the sum of a nonconstant family. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem paid (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) (n : ℕ) :
    Report.FiniteCost p.μ (S.observable p V n) := by
  refine (Report.finer (Y := S.observable p V n)
    (Report.uniform p.μ (Scheme.raw A n)).1 ?_).1
  refine ae_of_all _ fun x => ae_of_all _ fun y e => ?_
  apply congrArg (S.select (S.carrier p) V)
  rw [←Scheme.letters,←Scheme.letters]
  exact congrArg List.ofFn e

theorem compare_free (e : Ambient p S) (P : Family p S.Y S.f)
    (l : ∀ s ∈ p.active, P.val s ≤ V) (n : ℕ) :
    Report.H p.μ (S.observable p V n) ≤ (S.scheme P).free p.μ n := by
  let r := (S.scheme P).representative n
  have good : ∀ᵐ x ∂p.μ, ∀ z : E,
      points S.f (chunk n x) z - points S.f (List.ofFn (r x)) z ∈ V := by
    filter_upwards [p.active_ae,(p.moves n).quasiMeasurePreserving.ae p.active_ae] with x ix jx z
    have z' : z ∈ p.room S.Y (p.state (shift n x)) := by
      rw [e.each _ jx]
      exact AffineSubspace.mem_top _ _ _
    exact l _ ix ((S.scheme P).same_iff.mp ((S.scheme P).represents n x) z z')
  refine (Report.finer (Report.uniform p.μ r).1 ?_).2
  filter_upwards [good] with x hx
  filter_upwards [good] with y hy eq
  apply (e.observed _ _ _ _).mpr
  intro z
  rw [eq] at hy
  simpa only [sub_sub_sub_cancel_right] using V.sub_mem (hy z) (hx z)

theorem compare_charge (e : Ambient p S) (i : ∀ a, direction (S.f a) V = V) (n : ℕ) :
    (S.scheme (intersection p i)).charge p.μ n ≤ Report.H p.μ (S.observable p V n) := by
  let d := S.scheme (intersection p i)
  refine Report.conditional_finer (paid ..) (Report.uniform _ _).1 ?_
  filter_upwards [p.active_ae] with x hx
  filter_upwards [p.active_ae] with y hy ends eq
  apply (d.representative_eq n ends).mpr
  apply d.same_iff.mpr
  intro z _
  change _ ∈ (intersection p i).val (p.state y)
  rw [e.fixed i hy]
  exact (e.observed V n y x).mp eq z

end Cost

end CutOverlaps.History.Junction
end

/-! Taking the endpoint bounds to the limit. All rates here use
natural log and the original number of letters. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

theorem free_limit (P : Family p S.Y S.f) :
    Tendsto (fun n : ℕ => (S.scheme P).free p.μ n * Real.log 2 / n)
      atTop (𝓝 (S.rate P)) := by
  have l := ((S.scheme P).free_rate (B:=univ) MeasurableSet.univ (by simp)).mul_const (Real.log 2)
  simpa only [ProbabilityTheory.cond_univ,mul_div_right_comm _ (Real.log 2)] using l

theorem speed (e : Ambient p S) (i : ∀ a, direction (S.f a) V = V) :
    Tendsto (fun n : ℕ => S.entropy p V n / n) atTop (𝓝 (S.rate (intersection p i))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (S.endpoint_limit _)
    (free_limit (S:=S) _) (fun n => ?_) (fun n => ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (compare_charge e i n) log_two_pos.le) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (compare_free e _ (fun _ hs => (e.fixed i hs).le) n) log_two_pos.le) (Nat.cast_nonneg _)

theorem rate_eq (e : Ambient p S) (i : ∀ a, direction (S.f a) V = V) :
    S.speed p V = S.rate (intersection p i) := (speed e i).limUnder_eq

theorem speed_limit (e : Ambient p S) (i : ∀ a, direction (S.f a) V = V) :
    Tendsto (fun n : ℕ => S.entropy p V n / n) atTop (𝓝 (S.speed p V)) := by
  rw [rate_eq e i]
  exact speed e i

theorem price_le (e : Ambient p S) (P : Family p S.Y S.f)
    (l : ∀ s ∈ p.active, P.val s ≤ V) (i : ∀ a, direction (S.f a) V = V) :
    S.speed p V ≤ S.rate P := by
  refine le_of_tendsto_of_tendsto (speed_limit e i) (free_limit P) (Eventually.of_forall fun n => ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (compare_free e P l n)
    log_two_pos.le) (Nat.cast_nonneg _)

end Cost

end CutOverlaps.History.Junction
end

/-! Submodularity of ordinary entropy for exact quotient maps.
A pair of reports is exactly the report for the intersection; either
one alone determines the report for the sum. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem knows (p : Law A) (S : Similarities A E) (h : V ≤ W) (n : ℕ) :
    Report.H p.μ ((S.observable p V n).pair (S.observable p W n)) ≤
      Report.H p.μ (S.observable p V n) := by
  refine (Report.finer (paid S p V n) ?_).2
  refine ae_of_all _ fun x => ae_of_all _ fun y e => Prod.ext e ?_
  exact (S.observe_eq ..).mpr (fun z hz => h ((S.observe_eq ..).mp e z hz))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem entropy_lattice (p : Law A) (S : Similarities A E) (V W : Submodule ℝ E) (n : ℕ) :
    S.entropy p (V ⊓ W) n + S.entropy p (V ⊔ W) n ≤ S.entropy p V n + S.entropy p W n := by
  letI := upgradeStandardBorel A
  have h := Report.submodular (paid S p V n) (paid S p W n) (paid S p (V ⊔ W) n)
  have a : Report.H p.μ (S.observable p (V ⊓ W) n) ≤
      Report.H p.μ ((S.observable p V n).pair (S.observable p W n)) := by
    refine (Report.finer (Report.combined (paid S p V n) (paid S p W n)).1 ?_).2
    refine ae_of_all _ fun x => ae_of_all _ fun y e => (S.observe_eq ..).mpr ?_
    exact fun z hz => ⟨(S.observe_eq ..).mp (congrArg Prod.fst e) z hz,
      (S.observe_eq ..).mp (congrArg Prod.snd e) z hz⟩
  unfold Similarities.entropy
  rw [←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add a le_rfl).trans (h.trans
    (add_le_add (knows p S le_sup_left n) (knows p S le_sup_right n)))) log_two_pos.le

end Cost

end CutOverlaps.History.Junction
end

/-! Submodularity of the ordinary scores, with the same
normalization on any interval of invariant planes. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

def score (p : Law A) (S : Similarities A E) (U V : Submodule ℝ E) :=
  dimension V - dimension U + S.speed p V / Trip.chi p S.ρ

omit [Fintype A] [Nonempty A] [FiniteDimensional ℝ E] [MeasurableSingletonClass A] [BorelSpace E] in
theorem stable_pair (e : Ambient p S) (v : S.stable p V) (w : S.stable p W) :
    S.stable p (V ⊓ W) ∧ S.stable p (V ⊔ W) := by
  constructor
  · apply e.stable
    exact fun a => ((Submodule.orderIsoMapComap (S.f a).linear).map_inf V W).trans
      (congrArg₂ (· ⊓ ·) (v.2 a) (w.2 a))
  apply e.stable
  exact fun a => ((Submodule.orderIsoMapComap (S.f a).linear).map_sup V W).trans
    (congrArg₂ (· ⊔ ·) (v.2 a) (w.2 a))

theorem submodular (e : Ambient p S) (v : S.stable p V) (w : S.stable p W) (U : Submodule ℝ E) :
    score p S U (V ⊓ W) + score p S U (V ⊔ W) ≤ score p S U V + score p S U W := by
  obtain ⟨x,y⟩ := stable_pair e v w
  have l : S.speed p (V ⊓ W) + S.speed p (V ⊔ W) ≤ S.speed p V + S.speed p W := by
    refine le_of_tendsto_of_tendsto ((speed_limit e x.2).add (speed_limit e y.2))
      ((speed_limit e v.2).add (speed_limit e w.2)) (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [←add_div,←add_div]
    exact div_le_div_of_nonneg_right (entropy_lattice p S V W n) (Nat.cast_nonneg _)
  have rank : dimension (V ⊔ W) + dimension (V ⊓ W) = dimension V + dimension W := by
    unfold dimension
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq V W
  have a := div_le_div_of_nonneg_right l (Trip.chi_pos p S.pos S.small).le
  rw [add_div,add_div] at a
  unfold score
  linarith only [rank,a]

end Cost

end CutOverlaps.History.Junction
end
