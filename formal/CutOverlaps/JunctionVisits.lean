import CutOverlaps.JunctionStates
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.MeasureTheory.Measure.Support

/-! Edges determine products along positive strings. We never use
a converse concatenation of positive edges. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

namespace Law
variable (p : Law A) {s t : ℕ}

theorem forward (h : p.route S T w) {P : Path A → Prop} (ae : ∀ᵐ x ∂p.μ, P x) :
    ∃ x ∈ S, shift w.length x ∈ T ∧ chunk w.length x = w ∧ P x := by
  obtain ⟨x,⟨hx,ht⟩,good⟩ := p.witness h
    ((p.moves_back w.length).quasiMeasurePreserving.ae ae)
  exact ⟨_,hx.1,by rwa [ahead],hx.2,good⟩

theorem route_left (h : p.route (p.cell s) T w) : s ∈ p.active := by
  obtain ⟨_,hs,_,_,ok⟩ := p.forward h p.active_ae
  exact (show p.state _ = s from hs) ▸ ok

theorem route_right (h : p.route S (p.cell t) w) : t ∈ p.active := by
  obtain ⟨_,⟨_,ht⟩,ok⟩ := p.witness h p.active_ae
  exact (show p.state _ = t from ht) ▸ ok

variable [Countable A]

theorem segment (n : ℕ) :
    ∀ᵐ x ∂p.μ, p.route (p.cell (p.state x)) (p.cell (p.state (shift n x))) (chunk n x) := by
  have every : ∀ᵐ x ∂p.μ, ∀ s t w, x ∈ arrival (p.cell s) w →
      x ∈ p.cell t → p.route (p.cell s) (p.cell t) w :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => p.witnessed _ _
  filter_upwards [(p.moves n).quasiMeasurePreserving.ae every] with x h
  exact h _ _ _ (arrives n (show x ∈ p.cell (p.state x) from rfl)) rfl

theorem edge_ae : ∀ᵐ x ∂p.μ, p.edge (p.state x) (x 0) (p.state (shift 1 x)) := by
  simpa only [chunk_one,Nat.cast_one,edge] using p.segment 1

end Law

def move (f : A → X ≃ X) : List A → X ≃ X
  | [] => Equiv.refl _
  | i::w => (move f w).trans (f i)

omit [MeasurableSpace A] in
theorem move_append (f : A → X ≃ X) (w u : List A) (x : X) :
    move f (w ++ u) x = move f w (move f u x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append,move,Equiv.trans_apply,ih]

variable {p : Law A} {s t : ℕ} {f : A → X ≃ X} {V : ℕ → X}

def Along (p : Law A) (f : A → X ≃ X) (V : ℕ → X) :=
  ∀ s a t, p.edge s a t → f a (V t) = V s

variable [Countable A]

theorem Along.each (h : Along p f V) (n : ℕ) :
    ∀ᵐ x ∂p.μ, move f (chunk n x) (V (p.state (shift n x))) = V (p.state x) := by
  induction n with
  | zero => simp [chunk,move]
  | succ n ih =>
    filter_upwards [ih,(p.moves n).quasiMeasurePreserving.ae p.edge_ae] with x hx e
    rw [chunk_add,move_append,chunk_one,Nat.cast_add,shift_add,Nat.cast_one]
    exact (congrArg (move f (chunk n x)) (h _ _ _ e)).trans hx

theorem Along.product (h : Along p f V)
    (hw : p.route (p.cell s) (p.cell t) w) : move f w (V t) = V s := by
  obtain ⟨x,hx,hy,e,ok⟩ := p.forward hw (h.each w.length)
  rw [show p.state x = s from hx,show p.state _ = t from hy,e] at ok
  exact ok

end CutOverlaps.History.Junction
end

/-! A loop invariant value over any past event extends to an edge
equivariant function of the common state. Its value at a single active
state determines it everywhere on the active state set. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

variable {p : Law A} {s t : ℕ} {f : A → X ≃ X} {V W : ℕ → X}

def Transported (p : Law A) (S : Set (Path A)) (f : A → X ≃ X) (z : X) (V : ℕ → X) :=
  ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w → move f w (V (p.state x)) = z

def Fixed (p : Law A) (S : Set (Path A)) (f : A → X ≃ X) (z : X) :=
  ∀ w, p.route S S w → move f w z = z

variable [Countable A] {z : X}

omit [Countable A] in
theorem Transported.along (h : Transported p S f z V) (m : MeasurableSet S)
    (live : p.μ S ≠ 0) : Along p f V := by
  intro i a j e
  obtain ⟨x,hx,hy,eq,good,next,⟨w,hw⟩⟩ := p.forward e
    (h.and (((p.moves 1).quasiMeasurePreserving.ae h).and (p.reached m live)))
  have back := next _ (arrives_add hw 1)
  rw [move_append,show p.state (shift (1:ℕ) x) = j from hy,
    show chunk 1 x = [a] from eq] at back
  have now := good _ hw
  rw [show p.state x = i from hx] at now
  exact (move f w).injective (back.trans now.symm)

omit [Countable A] in
theorem Transported.here (h : Transported p S f z V) :
    ∀ᵐ x ∂p.μ, x ∈ S → V (p.state x) = z := by
  filter_upwards [h] with x hx
  intro e
  exact hx [] (by simp [arrival,chunk,e])

theorem Fixed.extend [MeasurableSingletonClass A] (h : Fixed p S f z)
    (m : Seen past S) (live : p.μ S ≠ 0) :
    ∃ V : ℕ → X, Transported p S f z V := by
  have eq (w u : List A) (e : p.route S S (w ++ u)) :
      (move f w).symm z = move f u z := by
    rw [Equiv.symm_apply_eq,←move_append,h _ e]
  obtain ⟨W,ok⟩ := p.descend m live (fun w => (move f w).symm z) (fun u => move f u z) eq
  refine ⟨W,?_⟩
  filter_upwards [ok] with x hx
  intro w hw
  rw [←hx w hw,Equiv.apply_symm_apply]

theorem Along.fixed (h : Along p f V) (s : ℕ) :
    Fixed p (p.cell s) f (V s) := fun _ e => h.product e

theorem Along.unique (v : Along p f V) (u : Along p f W)
    (hs : s ∈ p.active) (eq : V s = W s) : EqOn V W p.active := by
  intro t ht
  obtain ⟨w,e⟩ := p.connected (p.cell_m s) hs ht
  exact (move f w).injective ((v.product e).trans (eq.trans (u.product e).symm))

end CutOverlaps.History.Junction
end

/-! Actions on points, affine subspaces and their directions. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Law A} {s t : ℕ} {z : E}
    {f : A → E ≃ᵃ[ℝ] E} {L L' : AffineSubspace ℝ E} {V W : Submodule ℝ E}

def spaces (e : E ≃ᵃ[ℝ] E) : AffineSubspace ℝ E ≃ AffineSubspace ℝ E where
  toFun := AffineSubspace.map e.toAffineMap
  invFun := AffineSubspace.comap e.toAffineMap
  left_inv L := AffineSubspace.comap_map_eq_of_injective e.injective L
  right_inv L := by
    ext y
    exact ⟨fun h => AffineSubspace.map_comap_le _ _ h,fun h =>
      AffineSubspace.mem_map.mpr ⟨e.symm y,by
        rw [AffineSubspace.mem_comap,AffineEquiv.coe_toAffineMap,e.apply_symm_apply]; exact h,
        e.apply_symm_apply _⟩⟩

def direction (e : E ≃ᵃ[ℝ] E) := (Submodule.orderIsoMapComap e.linear).toEquiv

def points (f : A → E ≃ᵃ[ℝ] E) (w : List A) := move (AffineEquiv.toEquiv ∘ f) w

def flats (f : A → E ≃ᵃ[ℝ] E) (w : List A) := move (spaces ∘ f) w

def planes (f : A → E ≃ᵃ[ℝ] E) (w : List A) := move (direction ∘ f) w

omit [MeasurableSpace A] in
theorem acts (f : A → E ≃ᵃ[ℝ] E) (w : List A) :
    points f w z ∈ flats f w L ↔ z ∈ L := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (f a).toAffineMap (points f w z) ∈ (flats f w L).map (f a).toAffineMap ↔ _
    exact (AffineSubspace.mem_map_iff_mem_of_injective (f a).injective).trans ih

omit [MeasurableSpace A] in
theorem directs (f : A → E ≃ᵃ[ℝ] E) (w : List A) (L : AffineSubspace ℝ E) :
    (flats f w L).direction = planes f w L.direction := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((flats f w L).map (f a).toAffineMap).direction =
      direction (f a) (planes f w L.direction)
    rw [AffineSubspace.map_direction,ih]
    rfl

omit [MeasurableSpace A] in
theorem directs_back (f : A → E ≃ᵃ[ℝ] E) (w : List A) (L : AffineSubspace ℝ E) :
    ((flats f w).symm L).direction = (planes f w).symm L.direction := by
  apply (planes f w).injective
  rw [←directs,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [MeasurableSpace A] in
theorem rank (f : A → E ≃ᵃ[ℝ] E) (w : List A) (V : Submodule ℝ E) :
    finrank ℝ (planes f w V) = finrank ℝ V := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ((f a).linear.finrank_map_eq (planes f w V)).trans ih

omit [MeasurableSpace A] in
theorem ordered (f : A → E ≃ᵃ[ℝ] E) (w : List A) :
    planes f w V ≤ planes f w W ↔ V ≤ W := by
  induction w with
  | nil => rfl
  | cons a w ih => exact (Submodule.orderIsoMapComap (f a).linear).le_iff_le.trans ih

end CutOverlaps.History.Junction
end

/-! A family fixed by the positive first returns is fixed by every
realized loop. No Markov property is used in taking the subloops. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

namespace Law
variable (p : Law A) {s t : ℕ}

def excursion (S : Set (Path A)) (w : List A) :=
  {x | x ∈ S ∧ shift w.length x ∈ S ∧ chunk w.length x = w ∧
    ∀ j : ℕ, 0 < j → j < w.length → shift j x ∉ S}

def first (S : Set (Path A)) (w : List A) :=
  0 < w.length ∧ p.μ (excursion S w) ≠ 0

variable [Countable A]

theorem first_route (h : p.first S w) : p.route S S w := by
  obtain ⟨x,⟨hx,hy,hw,_⟩,good⟩ := p.witness h.2
    ((p.moves w.length).quasiMeasurePreserving.ae (p.witnessed S S))
  exact good w (by simpa only [hw] using arrives w.length hx) hy

theorem split (s : ℕ) (h : p.route (p.cell s) (p.cell s) w) (ne : 0 < w.length) :
    p.first (p.cell s) w ∨
      ∃ a b, w = a ++ b ∧ a.length < w.length ∧ b.length < w.length ∧
        p.route (p.cell s) (p.cell s) a ∧ p.route (p.cell s) (p.cell s) b := by
  have all := ae_all_iff.mpr (fun n => p.segment n)
  obtain ⟨x,hx,hy,e,event,start,each⟩ := p.forward h
    ((p.occurs (excursion (p.cell s) w)).and (all.and
      (ae_all_iff.mpr fun j => (p.moves j).quasiMeasurePreserving.ae all)))
  by_cases visit : ∃ j : ℕ, 0 < j ∧ j < w.length ∧ shift j x ∈ p.cell s
  · obtain ⟨j,pj,lt,mid⟩ := visit
    let k := w.length-j
    have sum : j+k = w.length := by unfold k; omega
    have a := start j
    have b := each j k
    have id : shift k (shift j x) = shift w.length x := by
      rw [add_at,←Nat.cast_add,sum]
    rw [show p.state x = s from hx,show p.state _ = s from mid] at a
    rw [id,show p.state _ = s from mid,show p.state _ = s from hy] at b
    refine Or.inr ⟨chunk j x,chunk k (shift j x),?_,by simpa using lt,
      by rw [length_chunk]; omega,a,b⟩
    rw [←chunk_add,sum,e]
  exact Or.inl ⟨ne,event ⟨hx,hy,e,fun j pj lt here => visit ⟨j,pj,lt,here⟩⟩⟩

theorem first_fixed {f : A → X ≃ X} {z : X}
    (key : ∀ w, p.first (p.cell s) w → move f w z = z) :
    Fixed p (p.cell s) f z := by
  intro w hw
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases pos : 0 < w.length
    · rcases p.split s hw pos with h|⟨a,b,rfl,la,lb,ha,hb⟩
      · exact key w h
      rw [move_append,ih b lb hb,ih a la ha]
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e]
    rfl

end Law

end CutOverlaps.History.Junction
end

/-! An equivariant point and its smallest possible affine carrier
on a positive past event. No regular conditional distributions are
needed to choose that event or to transport its carrier. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Law A} {s t : ℕ} {z : E}
    {f : A → E ≃ᵃ[ℝ] E} {L L' : AffineSubspace ℝ E} {V W : Submodule ℝ E}

def Coded (f : A → E ≃ᵃ[ℝ] E) (Y : Path A → E) : Prop :=
  ∀ x, Y x = f (x 0) (Y (shift 1 x))

def Carries (p : Law A) (Y : Path A → E) (S : Set (Path A)) (L : AffineSubspace ℝ E) : Prop :=
  ∀ᵐ x ∂p.μ, x ∈ S → Y x ∈ L

structure Seed (p : Law A) (Y : Path A → E) where
  S : Set (Path A)
  prior : Seen past S
  live : p.μ S ≠ 0
  L : AffineSubspace ℝ E
  supports : Carries p Y S L
  low : ∀ T, Seen past T → p.μ T ≠ 0 → ∀ M, Carries p Y T M →
    finrank ℝ L.direction ≤ finrank ℝ M.direction

variable {Y : Path A → E}

theorem seed (p : Law A) (Y : Path A → E) : Nonempty (Seed p Y) := by
  let P := fun n => ∃ S, Seen past S ∧ p.μ S ≠ 0 ∧ ∃ L : AffineSubspace ℝ E,
    Carries p Y S L ∧ finrank ℝ L.direction = n
  have some : ∃ n, P n :=
    ⟨_,univ,Seen.all _,by simp,⊤,Eventually.of_forall fun _ _ => AffineSubspace.mem_top _ _ _,rfl⟩
  obtain ⟨S,prior,live,L,h,eq⟩ := Nat.find_spec some
  refine ⟨S,prior,live,L,h,?_⟩
  intro T m pos M covers
  rw [eq]
  exact Nat.find_min' some ⟨T,m,pos,M,covers,rfl⟩

omit [MeasurableSpace A] in
theorem Coded.iterate (c : Coded f Y) (x : Path A) (n : ℕ) :
    Y x = points f (chunk n x) (Y (shift n x)) := by
  induction n with
  | zero => simp [chunk,points,move]
  | succ n ih =>
    rw [chunk_add,points,move_append,chunk_one,Nat.cast_add,Nat.cast_one,shift_add]
    exact ih.trans (congrArg (points f (chunk n x)) (c (shift n x)))

theorem Carries.pulled (h : Carries p Y S L) (c : Coded f Y) (w : List A) :
    Carries p Y (arrival S w) ((flats f w).symm L) := by
  filter_upwards [(p.moves_back w.length).quasiMeasurePreserving.ae h] with x hx
  intro hw
  have mem := hx hw.1
  rw [c.iterate _ w.length,hw.2,ahead] at mem
  rwa [←acts f w,Equiv.apply_symm_apply]

theorem Carries.live (h : Carries p Y S L) (pos : p.μ S ≠ 0) : (L : Set E).Nonempty := by
  obtain ⟨x,hx,ok⟩ := p.witness pos h
  exact ⟨_,ok hx⟩

end CutOverlaps.History.Junction
end

/-! A positive loop through a minimum-dimensional carrier fixes that
very affine subspace. The argument uses injectivity and stationarity,
without a compact group extension. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Law A} {s t : ℕ} {z : E}
    {f : A → E ≃ᵃ[ℝ] E} {L L' : AffineSubspace ℝ E} {V W : Submodule ℝ E}

variable [FiniteDimensional ℝ E] {Y : Path A → E}

namespace Seed
variable (d : Seed p Y)

theorem limit (hS : Seen past S) (pos : p.μ S ≠ 0) (a : Carries p Y S L)
    (rank : finrank ℝ L.direction ≤ finrank ℝ d.L.direction) (b : Carries p Y S L') :
    L ≤ L' := by
  have both : Carries p Y S (L ⊓ L') := by
    filter_upwards [a,b] with x h k
    exact fun hx => ⟨h hx,k hx⟩
  have he : (L ⊓ L').direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le inf_le_left)
      (le_antisymm (Submodule.finrank_mono (AffineSubspace.direction_le inf_le_left))
        (rank.trans (d.low S hS pos _ both)))
  exact inf_eq_left.mp (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le he
    (both.live pos) inf_le_left)

omit [FiniteDimensional ℝ E] in
theorem back_rank (f : A → E ≃ᵃ[ℝ] E) (w : List A) :
    finrank ℝ ((flats f w).symm d.L).direction = finrank ℝ d.L.direction := by
  rw [directs_back,←rank f w ((planes f w).symm d.L.direction),Equiv.apply_symm_apply]

variable [Countable A] [MeasurableSingletonClass A]

theorem loop (c : Coded f Y) : Fixed p d.S (spaces ∘ f) d.L := by
  intro w hw
  have m := (d.prior.arrival w).inter d.prior
  let S := arrival d.S w ∩ d.S
  have a : Carries p Y S d.L :=
    d.supports.mono fun _ h hx => h hx.2
  have b : Carries p Y S ((flats f w).symm d.L) :=
    (d.supports.pulled c w).mono fun _ h hx => h hx.1
  have equal := le_antisymm (d.limit m hw a le_rfl b) (d.limit m hw b (d.back_rank f w).le a)
  change flats f w d.L = d.L
  exact ((flats f w).eq_symm_apply.mp equal)

end Seed

end CutOverlaps.History.Junction
end

/-! The state carrier is exactly the affine span of the actual
conditional distribution. It is minimal even after any further
positive-probability restriction on the past. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Law A} {s t : ℕ} {z : E}
    {f : A → E ≃ᵃ[ℝ] E} {L L' : AffineSubspace ℝ E} {V W : Submodule ℝ E}

variable [FiniteDimensional ℝ E] {Y : Path A → E}

variable [MeasurableSpace E] [BorelSpace E]

def Law.room (p : Law A) (Y : Path A → E) (s : ℕ) :=
  affineSpan ℝ ((p.atState s).map Y).support

omit [BorelSpace E] in
theorem Law.room_carries (p : Law A) (m : Measurable Y) (s : ℕ) :
    Carries p Y (p.cell s) (p.room Y s) := by
  apply (p.at_iff s).mp
  have h : ∀ᵐ x ∂((p.atState s).map Y), x ∈ ((p.atState s).map Y).support :=
    Measure.support_mem_ae
  exact (ae_of_ae_map m.aemeasurable h).mono fun _ hx => subset_affineSpan ℝ _ hx

theorem Law.room_le (p : Law A) (m : Measurable Y) (h : Carries p Y (p.cell s) L) :
    p.room Y s ≤ L := by
  have closed := L.closed_of_finiteDimensional
  have inside : ∀ᵐ z ∂(p.atState s).map Y, z ∈ (L : Set E) :=
    (ae_map_iff m.aemeasurable closed.measurableSet).mpr ((p.at_iff s).mpr h)
  exact affineSpan_le.mpr (Measure.support_subset_of_isClosed closed inside)

def Atlas (p : Law A) (Y : Path A → E) (f : A → E ≃ᵃ[ℝ] E) :=
  Along p (spaces ∘ f) (p.room Y)

namespace Seed

variable [Countable A] {d : Seed p Y} {R : ℕ → AffineSubspace ℝ E}

theorem identifies (c : Coded f Y) (m : Measurable Y)
    (h : Transported p d.S (spaces ∘ f) d.L R) (hs : s ∈ p.active) :
    p.room Y s = R s ∧ finrank ℝ (R s).direction = finrank ℝ d.L.direction := by
  have reached := p.reached d.prior.meas d.live
  have eq : ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival d.S w → R (p.state x) = (flats f w).symm d.L := by
    filter_upwards [h] with x hx
    exact fun w hw => (flats f w).eq_symm_apply.mpr (hx w hw)
  have rank : finrank ℝ (R s).direction = finrank ℝ d.L.direction := by
    obtain ⟨x,here,⟨w,hw⟩,ok⟩ := p.witness hs (reached.and eq)
    rw [←show p.state x = s from here,ok w hw,d.back_rank]
  have all : ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival d.S w → Y x ∈ (flats f w).symm d.L :=
    ae_all_iff.mpr (fun w => d.supports.pulled c w)
  have covers : Carries p Y (p.cell s) (R s) := by
    filter_upwards [reached,eq,all] with x visit key hit
    intro here
    obtain ⟨w,hw⟩ := visit
    rw [←show p.state x = s from here,key w hw]
    exact hit _ hw
  exact ⟨le_antisymm (p.room_le m covers)
    (d.limit (p.prior s) hs covers rank.le (p.room_carries m s)),rank⟩

end Seed

end CutOverlaps.History.Junction
end

/-! State carriers for countable stationary codes of affine bijections.
Restriction to any positive past event within a state preserves its hull. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Law A} {s t : ℕ} {z : E}
    {f : A → E ≃ᵃ[ℝ] E} {L L' : AffineSubspace ℝ E} {V W : Submodule ℝ E}

variable [FiniteDimensional ℝ E] {Y : Path A → E}

variable [MeasurableSpace E] [BorelSpace E]

theorem geometry [Countable A] [MeasurableSingletonClass A]
    (p : Law A) (c : Coded f Y) (m : Measurable Y) :
    Atlas p Y f ∧
    (∀ s ∈ p.active, ∀ t ∈ p.active, finrank ℝ (p.room Y s).direction =
      finrank ℝ (p.room Y t).direction) ∧
    ∀ s ∈ p.active, ∀ S, Seen past S → S ⊆ p.cell s → p.μ S ≠ 0 →
      ∀ M, Carries p Y S M → p.room Y s ≤ M := by
  obtain ⟨d⟩ := seed p Y
  obtain ⟨R,h⟩ := (d.loop c).extend d.prior d.live
  have hit := fun {s : ℕ} (hs : s ∈ p.active) => Seed.identifies c m h hs
  have dim (s : ℕ) (hs : s ∈ p.active) :
      finrank ℝ (p.room Y s).direction = finrank ℝ d.L.direction := by
    rw [(hit hs).1,(hit hs).2]
  refine ⟨?_,fun s hs t ht => (dim s hs).trans (dim t ht).symm,?_⟩
  · intro s a t e
    rw [(hit (p.route_left e)).1,(hit (p.route_right e)).1]
    exact h.along d.prior.meas d.live s a t e
  intro s hs S seen sub pos M cover
  have orig : Carries p Y S (p.room Y s) :=
    (p.room_carries m s).mono fun _ h hx => h (sub hx)
  exact d.limit seen pos orig (dim s hs).le cover

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Atlas.tangent (a : Atlas p Y f) :
    Along p (direction ∘ f) (fun s => (p.room Y s).direction) := by
  intro s i t h
  change planes f [i] (p.room Y t).direction = (p.room Y s).direction
  rw [←directs]
  exact congrArg AffineSubspace.direction (a s i t h)

end CutOverlaps.History.Junction
end
