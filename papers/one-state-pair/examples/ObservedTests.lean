import OneStatePair.PairLine

/-!
# Explicit tests with identity rotations and one contraction ratio

This is the special case described after the finite test theorem in
Section 2. A positive pair forces precisely the direction of its
translation difference. For several pairs the minimal solution is
their span. The ambient space may exceed the conditional affine hull.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Translations
variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {g : SimInput A E}
    {n s : ℕ} {B : Set (Path A)}

/-- The vector is computed by evaluating the two words at the origin.
The origin need not belong to the terminal affine hull. -/
def difference (g : SimInput A E) (j : Test A n) :=
  points g.f (List.ofFn j.2.1) 0 - points g.f (List.ofFn j.2.2) 0

/-- Both words occur at the same pair of endpoints, outside the
deletion. The condition is independent of the candidate family. -/
def observed (p : Law A) (B : Set (Path A)) (j : Test A n) :=
  occurs p B (j.1,j.2.1) ∧ occurs p B (j.1,j.2.2)

omit [Nonempty A] in
private theorem route {a : ℕ × ℕ} {w : Word A n}
    (pos : occurs p B (a,w)) : p.route (p.cell a.1) (p.cell a.2) (List.ofFn w) := by
  obtain ⟨x,hx,go⟩ := p.witness (ENNReal.toReal_pos_iff.mp pos).1.ne' (p.segment n)
  have data : ((p.state x,p.state (shift n x)),block 0 n x) = (a,w) := hx.2
  have id := Prod.mk.inj data
  rw [←id.1,←id.2,Scheme.letters]
  exact go

variable (still : ∀ a, g.U a = LinearIsometryEquiv.refl ℝ E)
    {r : ℝ} (scale : ∀ a, g.r a = r)

include still in
private theorem fixed (V : Submodule ℝ E) (a : A) :
    direction (g.system.f a) V = V := by
  change direction (g.f a) V = V
  rw [g.rotation,still]
  exact Submodule.map_id V

include still in
theorem constant (V : Candidate p g.system) {t : ℕ}
    (hs : s ∈ p.active) (ht : t ∈ p.active) : V.val s = V.val t := by
  obtain ⟨w,valid⟩ := p.connected (p.cell_m s) hs ht
  rw [←V.property.along.product valid]
  suffices ∀ u, planes g.system.f u (V.val t) = V.val t from this w
  intro u
  induction u with
  | nil => rfl
  | cons a u ih =>
    change direction (g.system.f a) (planes g.system.f u (V.val t)) = _
    rw [ih,fixed still]

include still scale

section Affine
omit [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]

private theorem evaluate (w : List A) (z : E) :
    points g.f w z = points g.f w 0 + r ^ w.length • z := by
  induction w with
  | nil => simp [points,move]
  | cons a w ih =>
    change g.f a (points g.f w z) = g.f a (points g.f w 0) + _
    rw [ih,g.act,g.act,still,scale,List.length_cons,pow_succ',mul_smul]
    change g.b a + r • (points g.f w 0 + r^w.length • z) =
      g.b a + r • points g.f w 0 + r • r^w.length • z
    rw [smul_add,add_assoc]

theorem independent_of_point (j : Test A n) (z : E) :
    points g.f (List.ofFn j.2.1) z - points g.f (List.ofFn j.2.2) z = difference g j := by
  rw [evaluate still scale _ z,evaluate still scale _ z,List.length_ofFn,List.length_ofFn,
    add_sub_add_right_eq_sub]
  rfl

end Affine

theorem criterion {j : Test A n} (seen : observed p B j) (hs : s ∈ p.active)
    (V : Candidate p g.system) : hit V j ↔ difference g j ∈ V.val s := by
  have walk := route seen.1
  obtain ⟨z,hz⟩ := (p.room_carries g.system.measurable _).live (p.route_right walk)
  rw [constant still V hs (p.route_left walk),hit,Scheme.same_iff]
  constructor
  · intro h
    rw [← independent_of_point still scale j z]
    exact h z hz
  intro mem y _
  change points g.f _ _ - points g.f _ _ ∈ V.val j.1.1
  rw [independent_of_point still scale j y]
  exact mem

theorem tangent {j : Test A n} (seen : observed p B j) (hs : s ∈ p.active) :
    difference g j ∈ (p.room g.system.Y s).direction := by
  let U := Windows.entire p g.system
  rw [← Windows.entire_active (S:=g.system) hs]
  apply (criterion still scale seen hs U).mp
  apply (g.system.scheme U).same_iff.mpr
  intro z hz
  change _ ∈ U.val j.1.1
  unfold U
  rw [Windows.entire_active (p.route_left (route seen.1))]
  exact AffineSubspace.vsub_mem_direction (((g.system.scheme U).image (route seen.1)).mpr hz)
    (((g.system.scheme U).image (route seen.2)).mpr hz)

def hull (g : SimInput A E) (F : Finset (Test A n)) :=
  Submodule.span ℝ (Set.range (fun j : F => difference g j.val))

/-- Equality with the span is equivalent to being the least compatible
solution, at any active state, even if different tests have different endpoints. -/
theorem least_iff {F : Finset (Test A n)} (seen : ∀ j ∈ F, observed p B j)
    (hs : s ∈ p.active) (V : Candidate p g.system) :
    IsLeast (pool (g.system.bottom p) hit F) V ↔ V.val s = hull g F := by
  have pass (W : Candidate p g.system) :
      W ∈ pool (g.system.bottom p) hit F ↔ hull g F ≤ W.val s := by
    rw [hull,Submodule.span_le]
    constructor
    · rintro ⟨_,all⟩ _ ⟨j,rfl⟩
      exact (criterion still scale (seen j.val j.property) hs W).mp (all j.val j.property)
    intro sub
    refine ⟨fun _ => bot_le,fun j hj => ?_⟩
    exact (criterion still scale (seen j hj) hs W).mpr (sub ⟨⟨j,hj⟩,rfl⟩)
  have inside : hull g F ≤ (p.room g.system.Y s).direction := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact tangent still scale (seen j.val j.property) hs
  let W := Similarities.intersection (S:=g.system) p (fixed still (hull g F))
  have realizes : W.val s = hull g F :=
    (Similarities.intersection_active _ hs).trans (inf_eq_left.mpr inside)
  constructor
  · intro best
    have le := best.2 ((pass W).mpr realizes.ge)
    exact le_antisymm ((le s).trans realizes.le) ((pass V).mp best.1)
  intro eq
  refine ⟨(pass V).mpr eq.ge,?_⟩
  intro U all
  exact (V.property.compare U.property hs).mp (eq.trans_le ((pass U).mp all))

/-- The sparse witness definition agrees exactly with a basis of
observed translation differences. Thus one may discard dependent lists. -/
theorem forced_iff (hs : s ∈ p.active) (V : Candidate p g.system) :
    forced s (g.system.bottom p) V n B ↔
    ∃ F : Finset (Test A n), (∀ j ∈ F, observed p B j) ∧
      LinearIndependent ℝ (fun j : F => difference g j.val) ∧ V.val s = hull g F := by
  have zero : height s (g.system.bottom p) = 0 := by
    change finrank ℝ (⊥ : Submodule ℝ E) = 0
    simp
  constructor
  · rintro ⟨F,sub,card,least⟩
    have seen : ∀ j ∈ F, observed p B j :=
      fun j hj => ⟨(sub hj).1,(sub hj).2.1⟩
    have eq := (least_iff still scale seen hs V).mp least
    refine ⟨F,seen,linearIndependent_iff_card_le_finrank_span.mpr ?_,eq⟩
    rw [Fintype.card_coe]
    rw [zero,add_zero,height,eq] at card
    exact card
  rintro ⟨F,seen,indep,eq⟩
  have least := (least_iff still scale seen hs V).mpr eq
  refine ⟨F,?_,?_,least⟩
  · intro j hj
    exact ⟨(seen j hj).1,(seen j hj).2,least.1.2 j hj⟩
  rw [zero,add_zero,height,eq]
  have same := linearIndependent_iff_card_eq_finrank_span.mp indep
  rw [Fintype.card_coe] at same
  exact same.le

end CutOverlaps.History.Junction.Witness.Translations
end
