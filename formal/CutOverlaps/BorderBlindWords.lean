import CutOverlaps.JunctionInteger

/-! Blindness is equality of the exact induced maps. Separation
asks for disjointness of the projected image cylinders, even if the
two continuations are unrelated. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

def blind (d : A → E ≃ᵃ[ℝ] E) (V : Submodule ℝ E) (u v : List A) :=
  ∀ z : E, points d u z - points d v z ∈ V

def apart (g : SimInput A E) (V : Submodule ℝ E) (u v : List A) :=
  ∀ x y : Path A, points g.f u (g.Y x) - points g.f v (g.Y y) ∉ V

def coincidence (d : A → E ≃ᵃ[ℝ] E) (V : Submodule ℝ E) (u v : List A) :=
  AffineSubspace.comap ((Trip.product d u).toAffineMap -ᵥ (Trip.product d v).toAffineMap)
    V.toAffineSubspace

omit [MeasurableSpace A] in
theorem coincidence_iff (z : E) :
    z ∈ coincidence d V u v ↔ points d u z - points d v z ∈ V := by
  rw [coincidence,AffineSubspace.mem_comap,Submodule.mem_toAffineSubspace,
    AffineMap.vsub_apply,AffineEquiv.coe_toAffineMap,AffineEquiv.coe_toAffineMap,
    Trip.product_apply,Trip.product_apply]
  rfl

omit [MeasurableSpace A] in
theorem proper (h : ¬blind d V u v) : coincidence d V u v ≠ ⊤ := by
  intro e
  exact h fun z => (coincidence_iff z).mp (by rw [e]; exact AffineSubspace.mem_top _ _ _)

omit [MeasurableSpace A] in
theorem suffix (e : blind d V u v) (w : List A) : blind d V (u ++ w) (v ++ w) := by
  intro z
  rw [points,points,move_append,move_append]
  exact e _

omit [MeasurableSpace A] in
theorem reverse (e : apart g V u v) : apart g V v u := by
  intro y x h
  exact e x y (by simpa using V.neg_mem h)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A sufficiently deep continuation about a point outside the
coincidence flat separates all projected continuations. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

omit [MeasurableSpace A] in
theorem pinches (g : SimInput A E) (x : Path A) {r : ℝ} (pr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Path A,
      dist (points g.f (chunk n x) (g.Y y)) (g.Y x) < r := by
  obtain ⟨q,R,pq,lq,_,b,_⟩ := g.contraction
  obtain ⟨M,_,bd⟩ := g.bounded
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one pq.le lq).mul_const (2*M)
  rw [zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds pr)] with n hn y
  rw [g.coded.iterate x n,g.word_dist]
  have z := g.factor_bound pq b (chunk n x)
  rw [length_chunk] at z
  exact (mul_le_mul z ((dist_le_norm_add_norm _ _).trans
    ((add_le_add (bd _) (bd _)).trans_eq (two_mul M).symm))
      dist_nonneg (pow_nonneg pq.le _)).trans_lt hn

omit [MeasurableSpace A] in
theorem probe (h : g.Y x ∉ coincidence g.f V u v) :
    ∀ᶠ n : ℕ in atTop, apart g V (u ++ chunk n x) (v ++ chunk n x) := by
  let F := fun z : E × E => points g.f u z.1 - points g.f v z.2
  have c (w : List A) : Continuous (points g.f w) := by
    have r := (Trip.product g.f w).continuous_of_finiteDimensional
    simpa only [show ⇑(Trip.product g.f w) = ⇑(points g.f w) from funext (Trip.product_apply g.f w)]
      using r
  have m : Continuous F := ((c u).comp continuous_fst).sub ((c v).comp continuous_snd)
  have open_set := V.closed_of_finiteDimensional.isOpen_compl.preimage m
  have here : (g.Y x,g.Y x) ∈ F ⁻¹' (V : Set E)ᶜ := mt (coincidence_iff _).mpr h
  obtain ⟨r,pr,inside⟩ := Metric.isOpen_iff.mp open_set _ here
  filter_upwards [pinches g x pr] with n ix y z
  rw [points,points,move_append,move_append]
  have e : (points g.f (chunk n x) (g.Y y),points g.f (chunk n x) (g.Y z)) ∈
      Metric.ball (g.Y x,g.Y x) r := Metric.mem_ball.mpr (by
    rw [Prod.dist_eq]
    exact max_lt (ix y) (ix z))
  exact inside e

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! One common probe simultaneous for all nonblind entries.
The property of being separated survives arbitrary extensions. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

omit [MeasurableSpace A] in
theorem extends_apart (e : apart g V u v) (a b : List A) :
    apart g V (u ++ a) (v ++ b) := by
  intro x y
  obtain ⟨z,f⟩ := insert_point g a x
  obtain ⟨t,k⟩ := insert_point g b y
  have r := e z t
  rw [f,k] at r
  rw [points,points,move_append,move_append]
  exact r

omit [MeasurableSpace A] [Fintype A] [FiniteDimensional ℝ E] in
theorem different (e : apart g V u v) : ¬blind g.f V u v := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty (Path A))
  exact e x x (h _)

omit [MeasurableSpace A] in
theorem detects (a : Spans g) (P : ℕ → Submodule ℝ E) {I : Set ℕ} (fin : I.Finite)
    (u v : List A) : ∃ w : List A, ∀ s ∈ I,
    ¬blind g.f (P s) u v → apart g (P s) (u ++ w) (v ++ w) := by
  let B := {s ∈ I | ¬blind g.f (P s) u v}
  have f : B.Finite := fin.subset (fun _ h => h.1)
  obtain ⟨w,h⟩ := avoids_all a f (fun s => coincidence g.f (P s) u v)
    (fun _ i => proper i.2)
  obtain ⟨x⟩ := (inferInstance : Nonempty (Path A))
  obtain ⟨y,e⟩ := insert_point g w x
  have m : ∀ᶠ n : ℕ in atTop, ∀ s ∈ B,
      apart g (P s) (u ++ chunk n y) (v ++ chunk n y) := by
    refine f.eventually_all.mpr fun s hs => probe ?_
    rw [e]
    exact h _ _ hs
  obtain ⟨n,hn⟩ := m.exists
  exact ⟨chunk n y,fun s hs b => hn s ⟨hs,b⟩⟩

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Cancel a common prefix on the appropriate quotient. If the
initial maps agree on a kernel, either prefix gives the same comparison. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

omit [MeasurableSpace A] in
theorem pull (e : planes d u W = V) (α β : E) :
    points d u α - points d u β ∈ V ↔ α - β ∈ W := by
  let f := Trip.product d u
  have eq : f.linear (α - β) = points d u α - points d u β := by
    rw [←Trip.product_apply,←Trip.product_apply]
    exact f.toAffineMap.linearMap_vsub α β
  rw [←eq,←e,←Trip.product_plane]
  change f.linear (α-β) ∈ W.map f.linear.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  simp

omit [MeasurableSpace A] in
theorem swap_pull (e : planes d u W = V) (b : blind d V u v) (α β : E) :
    points d u α - points d v β ∈ V ↔ α-β ∈ W := by
  rw [←pull e α β]
  constructor
  · intro h
    simpa only [sub_sub_sub_cancel_right] using V.sub_mem h (b β)
  intro h
  simpa only [sub_add_sub_cancel] using V.add_mem h (b β)

omit [MeasurableSpace A] in
theorem lift_blind (e : planes d u W = V) (q : blind d V u v) (r : blind d W a b) :
    blind d V (u ++ a) (v ++ b) := by
  intro z
  rw [points,points,move_append,move_append]
  exact (swap_pull e q _ _).mpr (r z)

omit [MeasurableSpace A] in
theorem lift_apart (e : planes g.f u W = V) (q : blind g.f V u v) (r : apart g W a b) :
    apart g V (u ++ a) (v ++ b) := by
  intro x y
  rw [points,points,move_append,move_append]
  exact mt (swap_pull e q _ _).mp (r x y)

omit [MeasurableSpace A] in
theorem unchanged (i : ∀ x, direction (d x) V = V) (w : List A) :
    planes d w V = V := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change direction (d x) (planes d w V) = V
    rw [ih,i]

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A pair with a fixed ambient collision and a dichotomy on
each state plane. Distinct planes may give the same answer. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

structure Pair (P : Family p g.system.Y g.system.f) (u v : List A) : Prop where
  length : u.length = v.length
  merged : blind g.f (join P) u v
  some : ∃ s ∈ p.active, apart g (P.val s) u v
  clean : ∀ s ∈ p.active, blind g.f (P.val s) u v ∨ apart g (P.val s) u v

theorem first_pair (sp : Spans g) (fin : p.active.Finite) (len : u.length = v.length)
    (m : blind g.f (join P) u v) (fail : ¬blind g.f (meet P) u v) :
    ∃ a b : List A, Pair P a b := by
  have ex : ∃ i ∈ p.active, ¬blind g.f (P.val i) u v := by
    by_contra! all
    apply fail
    intro z
    rw [meet,sInf_image]
    exact (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => all i hi z
  obtain ⟨i,hi,visible⟩ := ex
  obtain ⟨w,e⟩ := detects sp P.val fin u v
  refine ⟨u ++ w,v ++ w,by simp [len],suffix m w,⟨i,hi,e i hi visible⟩,fun s hs => ?_⟩
  by_cases test : blind g.f (P.val s) u v
  · exact Or.inl (suffix test _)
  exact Or.inr (e s hs test)

theorem well_placed (h : Full p) (fin : p.active.Finite) (e : Pair P u v)
    (hs : s ∈ p.active) : ∃ w : List A, ∃ i ∈ p.active,
      planes g.f (u ++ w) (P.val i) = P.val s ∧ apart g (P.val i) u v := by
  obtain ⟨i,hi,y⟩ := e.some
  obtain ⟨j,hj,r⟩ := all_inverse h fin P.property.along u hs
  obtain ⟨w,hw⟩ := p.connected (p.cell_m j) hj hi
  refine ⟨w,i,hi,?_,y⟩
  have q : planes g.f w (P.val i) = P.val j := P.property.along.product hw
  rw [planes,move_append]
  change planes g.f u (planes g.f w (P.val i)) = _
  rw [q]
  exact r

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Any blind starting state can be made visible while preserving
all already separated cylinders. There is no requirement that the two
words have the same permutation of the table. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

theorem extend_pair (h : Full p) (fin : p.active.Finite) (e : Pair P u v) (w : List A) :
    Pair P ((u ++ w) ++ u) ((v ++ w) ++ v) := by
  obtain ⟨s,hs,r⟩ := e.some
  have a (t) (q : apart g (P.val t) u v) :
      apart g (P.val t) ((u ++ w) ++ u) ((v ++ w) ++ v) :=
    extends_apart (extends_apart q _ _) _ _
  refine ⟨by simp [e.length],lift_blind (unchanged (join_stable h fin P) _)
    (suffix e.merged w) e.merged,⟨s,hs,a _ r⟩,fun t ht => ?_⟩
  rcases e.clean t ht with old | good
  · obtain ⟨j,hj,r⟩ := all_inverse h fin P.property.along (u ++ w) ht
    have k : planes g.f (u ++ w) (P.val j) = P.val t := r
    rcases e.clean j hj with eq | visible
    · exact Or.inl (lift_blind k (suffix old w) eq)
    exact Or.inr (lift_apart k (suffix old w) visible)
  exact Or.inr (a _ good)

def visible (P : Family p g.system.Y g.system.f) (u v : List A) :=
  {s ∈ p.active | apart g (P.val s) u v}

theorem advance (h : Full p) (fin : p.active.Finite) (e : Pair P u v)
    (hs : s ∈ p.active) (bad : ¬apart g (P.val s) u v) :
    ∃ a b, Pair P a b ∧ visible P u v ⊂ visible P a b := by
  obtain ⟨w,i,hi,eq,good⟩ := well_placed h fin e hs
  refine ⟨_,_,extend_pair h fin e w,?_,?_⟩
  · exact fun t ht => ⟨ht.1,extends_apart (extends_apart ht.2 _ _) _ _⟩
  exact fun sub => bad (sub (show s ∈ visible P ((u ++ w) ++ u) ((v ++ w) ++ v) from
    ⟨hs,lift_apart eq (suffix ((e.clean s hs).resolve_right bad) w) good⟩)).2

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A maximal number of visible states gives an equal-length
pair which separates every projected cylinder. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

theorem best (h : Full p) (fin : p.active.Finite) (e : Pair P u v) :
    ∃ a b, a.length = b.length ∧ blind g.f (join P) a b ∧
      ∀ s ∈ p.active, apart g (P.val s) a b := by
  let good := fun k => ∃ a b, Pair P a b ∧ (visible P a b).ncard = k
  let M := Nat.findGreatest good p.active.ncard
  have l (a b : List A) : visible P a b ⊆ p.active := fun _ h => h.1
  have m : good M := Nat.findGreatest_spec (ncard_le_ncard (l u v) fin) ⟨_,_,e,rfl⟩
  obtain ⟨a,b,y,k⟩ := m
  refine ⟨a,b,y.length,y.merged,fun s hs => ?_⟩
  by_contra bad
  obtain ⟨c,d,r,i⟩ := advance h fin y hs bad
  have small : (visible P c d).ncard ≤ M :=
    Nat.le_findGreatest (ncard_le_ncard (l c d) fin) (show good _ from ⟨c,d,r,rfl⟩)
  exact (ncard_lt_ncard i (fin.subset (l c d))).not_ge (small.trans_eq k.symm)

structure Pack (P : Family p g.system.Y g.system.f) {I : Type*} {n : ℕ}
    (K : I → Word A n) : Prop where
  merged : ∀ i j, blind g.f (join P) (List.ofFn (K i)) (List.ofFn (K j))
  clear : ∀ i j, i ≠ j → ∀ s ∈ p.active,
    apart g (P.val s) (List.ofFn (K i)) (List.ofFn (K j))

omit [MeasurableSpace A] [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]
    [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] in
theorem refl (d : A → E ≃ᵃ[ℝ] E) (V : Submodule ℝ E) (u : List A) :
    blind d V u u := fun _ => by rw [sub_self]; exact V.zero_mem

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Encode the separated pair by equally long tuples of actual letters. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem as_word (w : List A) (eq : w.length = n) : ∃ x : Word A n, List.ofFn x = w := by
  subst n
  exact ⟨w.get,List.ofFn_get w⟩

theorem binary (h : Full p) (fin : p.active.Finite) (e : Pair P u v) :
    ∃ n : ℕ, ∃ K : Bool → Word A n, Pack P K := by
  obtain ⟨a,b,len,merge,apart⟩ := best h fin e
  obtain ⟨x,ex⟩ := as_word a len
  obtain ⟨y,ey⟩ := as_word b rfl
  refine ⟨b.length,(fun i => if i then x else y),⟨?_,?_⟩⟩
  · intro i j
    cases i <;> cases j <;> simp only [Bool.false_eq_true,if_false,if_true,ex,ey]
    · exact refl _ _ _
    · exact fun z => by simpa using (join P).neg_mem (merge z)
    · exact merge
    exact refl _ _ _
  intro i j ne s hs
  cases i <;> cases j <;> simp only [Bool.false_eq_true,if_false,if_true,ex,ey] at ne ⊢
  · exact (ne rfl).elim
  · exact reverse (apart _ hs)
  · exact apart _ hs
  exact (ne rfl).elim

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Separation of arbitrarily long blocks follows from the
first differing symbol of the binary code. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

variable {I J : Type*} {K : I → Word A n} {F : J → Word A m}

theorem stack (h : Full p) (fin : p.active.Finite)
    (q : Pack P K) (r : Pack P F) :
    Pack P (fun i : I × J => Fin.append (K i.1) (F i.2)) := by
  constructor
  · intro i j
    rw [Scheme.append_letters,Scheme.append_letters]
    exact lift_blind (unchanged (join_stable h fin P) _) (q.merged i.1 j.1) (r.merged i.2 j.2)
  rintro ⟨a,b⟩ ⟨c,d⟩ ne s hs
  rw [Scheme.append_letters,Scheme.append_letters]
  by_cases diff : a = c
  · subst c
    obtain ⟨t,ht,e⟩ := all_inverse h fin P.property.along (List.ofFn (K a)) hs
    exact lift_apart e (refl _ _ _) (r.clear b d (fun eq => ne (by rw [eq])) _ ht)
  exact extends_apart (q.clear _ _ diff _ hs) _ _

theorem inject (q : Pack P K) : Function.Injective K := by
  intro i j e
  obtain ⟨x,hx⟩ := p.active_ae.exists
  by_contra bad
  have u := different (q.clear i j bad _ hx)
  rw [e] at u
  exact u (refl _ _ _)

theorem recode (q : Pack P K) {f : J → I} (e : Function.Injective f) :
    Pack P (K ∘ f) :=
  ⟨fun _ _ => q.merged _ _,fun _ _ n => q.clear _ _ (e.ne n)⟩

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Families of size 2ᵏ sharing the sum-quotient map and with
pairwise separated projected point images in every state. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

variable {I J : Type*} {K : I → Word A n} {F : J → Word A m}

theorem repeated (h : Full p) (fin : p.active.Finite)
    {K : Bool → Word A n} (q : Pack P K) (k : ℕ) :
    ∃ m : ℕ, ∃ F : (Fin k → Bool) → Word A m, Pack P F := by
  induction k with
  | zero =>
    exact ⟨n,fun _ => K false,⟨fun _ _ => q.merged false false,
      fun i j ne => (ne (Subsingleton.elim _ _)).elim⟩⟩
  | succ k ih =>
    obtain ⟨m,F,r⟩ := ih
    let f : (Fin (k+1) → Bool) → Bool × (Fin k → Bool) := fun i => (i 0,fun j => i j.succ)
    have e : Function.Injective f := by
      intro i j o
      funext l
      refine Fin.cases ?_ ?_ l
      · exact congrArg Prod.fst o
      exact fun l => congrFun (congrArg Prod.snd o) l
    exact ⟨_,_,recode (stack h fin q r) e⟩

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Two conditional entropy comparisons. Already determined
labels add no charge. Revealing a function of a report can be charged
against that report without paying again for the label. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {Ω X Y I J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → X} {G : Ω → Y}
    [Countable I] [Countable J]
open Report

theorem strip (K : Conditional μ F) (R : Report Ω I) (T : Report Ω J)
    (c : FiniteCost μ R) (d : FiniteCost μ T) {P : Ω → Prop} (good : ∀ᵐ x ∂μ, P x)
    (e : ∀ x y, P x → P y → F y = F x → R y = R x → T y = T x) :
    K.entropy (R.pair T) ≤ K.entropy R := by
  apply integral_mono_ae (K.cost _ (combined c d).1).1 (K.cost R c).1
  filter_upwards [good,K.row_ae good,K.fibre,K.positive R] with x hx hy fit live
  refine bits_le live (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hy,fit] with y gy eq yes
  exact Prod.ext yes (e x y hx gy eq yes)

variable [MeasurableSpace.CountablyGenerated Ω]

theorem subtract (K : Conditional μ F) (L : Conditional μ G)
    (R : Report Ω I) (T : Report Ω J)
    (c : FiniteCost μ R) (d : FiniteCost μ T)
    (next : ∀ x y, G x = G y ↔ F x = F y ∧ T x = T y)
    {P : Ω → Prop} (good : ∀ᵐ x ∂μ, P x)
    (e : ∀ x y, P x → P y → F y = F x → R y = R x → T y = T x) :
    K.entropy T + L.entropy R ≤ K.entropy R := by
  rw [←K.chain L R T c d next]
  exact strip K R T c d good e

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Simultaneously translating the conditioning data and report. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {Ω X Y I J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → X} {G : Ω → Y}
    [Countable I] [Countable J]
open Report

variable [MeasurableSpace X] [MeasurableEq X]

omit [IsProbabilityMeasure μ] in
theorem shifted (K : Conditional μ F) (m : Measurable F) {T B : Ω → Ω}
    (fw : MeasurePreserving T μ μ) (bw : MeasurePreserving B μ μ)
    (rt : Function.RightInverse B T) (R : Report Ω I) :
    (K.advance m fw bw rt).entropy (R.pull fw.measurable) = K.entropy R := by
  have a := integral_map fw.measurable.aemeasurable (show
    AEStronglyMeasurable (K.surprise R) (μ.map T) from (K.surprise_m R).aestronglyMeasurable)
  rw [fw.map_eq] at a
  refine Eq.trans ?_ a.symm
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold Conditional.surprise Conditional.probability Conditional.advance
  rw [ProbabilityTheory.Kernel.comap_apply,ProbabilityTheory.Kernel.map_apply _ bw.measurable,
    Measure.map_apply bw.measurable ((R.pull fw.measurable).fibre_m _)]
  congr 3
  ext y
  change R (T (B y)) = R (T x) ↔ _
  rw [rt y]
  rfl

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Reading one word and hiding only the identity within a single pack. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

def label (K : I → Word A n) (w : Word A n) : Word A n ⊕ Unit :=
  if w ∈ range K then .inr () else .inl w

omit [MeasurableSpace A] in
theorem hidden (K : I → Word A n) (a : I) : label K (K a) = .inr () := by
  simp [label]

omit [MeasurableSpace A] in
theorem options {r s : Word A n} (e : label K r = label K s) :
    r = s ∨ (∃ a, K a = r) ∧ (∃ b, K b = s) := by
  unfold label at e
  split_ifs at e with h k
  · exact Or.inr ⟨h,k⟩
  exact Or.inl (Sum.inl.inj e)

def row (n i : ℕ) (x : Path A) : Word A n := block 0 n (shift ((i*n:ℕ):ℤ) x)

def localView (K : I → Word A n) (x : Path A) :=
  (Bridge.exterior n x,label K (block 0 n x))

def reveal (K : I → Word A n) (t i : ℕ) (x : Path A) :=
  (Bridge.exterior (t*n) x,(fun j : Fin t => label K (row n j.val x)),block 0 (i*n) x)

variable [Fintype A] [MeasurableSingletonClass A]

theorem local_m (K : I → Word A n) : Measurable (localView K) :=
  (Bridge.exterior_m _).prodMk ((measurable_of_countable (label K)).comp (measurable_block 0 n))

theorem reveal_m (K : I → Word A n) (t i : ℕ) : Measurable (reveal K t i) := by
  refine (Bridge.exterior_m _).prodMk (Measurable.prodMk (measurable_pi_lambda _ ?_)
    (measurable_block _ _))
  exact fun j => (measurable_of_countable (label K)).comp
    ((measurable_block _ _).comp (measurable_shift _))

end CutOverlaps.History.Junction.Cost.Sharp
end
