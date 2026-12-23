import CutOverlaps.PlaceSelectCollisionSeparated

/-! Targets from the actual finite levels, and targets with a common
inner anchor. Distinctness after restriction or the insertion of
the anchor is proved by analytic continuation. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ} {n M : ℕ}
    (p : Normal F K D I V i q)

omit [Nonempty A] in
theorem level_size (F : RealMultipliers.OpenFamily Ω φ) (n : ℕ) :
    Fintype.card ↥(level F n) ≤ Fintype.card A ^ n := by
  rw [Fintype.card_coe]
  apply Finset.card_pow_le.trans
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans_eq (Finset.card_univ)) _

include p in
omit [Nonempty A] in
theorem recognize {g h : List A} (eq : EqOn (run g) (run h) I) : read F g = read F h := by
  have same := (F.hol g).eqOn_of_preconnected_of_eventuallyEq (F.hol h)
    F.conn.isPreconnected (p.core.sub p.zero)
    (eq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp p.room))
  exact act_ext.mp ((read_word F g).trans (same.trans (read_word F h).symm))

variable {X : Type*} [Fintype X]

def target (a : X → List A) (k : ℕ) (pos : 0 < k) (len : ∀ x, (a x).length = k)
    (one : Function.Injective (read F ∘ a)) (bound : Fintype.card X ≤ M^n) :
    Target φ I M n X :=
  ⟨k,pos,a,len,p.compact,fun x => (F.hol (a x)).continuousOn.mono p.base,
    fun _ _ eq => one (recognize p eq),bound⟩

def spelling (F : RealMultipliers.OpenFamily Ω φ) (x : ↥(level F n)) :=
  ((mem_level F).mp x.property).choose

omit [Nonempty A] in
theorem spelling_spec (F : RealMultipliers.OpenFamily Ω φ) (x : ↥(level F n)) :
    (spelling F x).length = n ∧ read F (spelling F x) = x.val :=
  ((mem_level F).mp x.property).choose_spec

def whole (n : ℕ) (pos : 0 < n) :
    Target φ I (Fintype.card A) n ↥(level F n) :=
  target p (spelling F) n pos (fun x => (spelling_spec F x).1)
    (fun x y eq => Subtype.ext ((spelling_spec F x).2.symm.trans
      (eq.trans (spelling_spec F y).2))) (level_size F n)

include p in
omit [Nonempty A] in
theorem cancel {g h : List A} (w : List A)
    (eq : EqOn (run (g ++ w)) (run (h ++ w)) I) : EqOn (run g) (run h) I := by
  have base := p.core.sub p.zero
  have nz := RealMultipliers.no_critical F.op (F.hol w) (Sets.injective_word F w) base
  have room : run w '' I ∈ 𝓝 (run w 0) := by
    rw [←(F.hol w 0 base).hasStrictDerivAt.map_nhds_eq nz]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp p.room)
  have same : EqOn (run g) (run h) (run w '' I) := by
    rintro _ ⟨z,hz,rfl⟩
    simpa only [app] using eq hz
  exact ((F.hol g).eqOn_of_preconnected_of_eventuallyEq (F.hol h)
    F.conn.isPreconnected (F.maps w base) (same.eventuallyEq_of_mem room)).mono p.base

def anchored (a : Target φ I M n X) (w : List A) : Target φ I M n X where
  length := a.length+w.length
  positive := Nat.add_pos_left a.positive _
  word := fun x => a.word x ++ w
  len := fun x => by rw [List.length_append,a.len]
  compact := p.compact
  regular := fun x => (F.hol (a.word x ++ w)).continuousOn.mono p.base
  unique := fun x y eq => a.unique x y (cancel p w eq)
  card := a.card

end CutOverlaps.History.Sets.Shield
