import CutOverlaps.PlaceSelectShieldDeck

/-! Isolate any free slot in a fixed template, including the case
where two free slots share a boundary. -/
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

omit [Fintype A] [Nonempty A]
namespace Deck
variable (S : Deck A) {n : ℕ}
inductive Placed : ∀ {r : ℕ}, (Word S.A r → List A) → Prop where
  | closed (p : List A) : Placed (fun _ : Word S.A 0 => p)
  | free : Placed (fun v : Word S.A 1 => S.letter (v 0))
  | join {k l m : ℕ} {f : Word S.A k → List A} {g : Word S.A l → List A}
      (count : k+l=m) (left : Placed f) (right : Placed g) :
      Placed (fun w : Word S.A m =>
        (f (fun i => w (Fin.cast count (Fin.castAdd l i)))) ++
          (g (fun i => w (Fin.cast count (Fin.natAdd k i)))))

variable {S} {f : Word S.A n → List A}

theorem Placed.before (ok : S.Placed f) (p : List A) :
    S.Placed (fun w => p ++ (f w)) := by
  have both := Placed.join (Nat.zero_add n) (Placed.closed p) ok
  have reading (i : Fin n) : Fin.cast (Nat.zero_add n) (Fin.natAdd 0 i) = i := by
    ext
    simp
  simpa only [reading] using both

theorem Placed.after (ok : S.Placed f) (p : List A) :
    S.Placed (fun w => (f w) ++ p) := by
  have both := Placed.join (Nat.add_zero n) ok (Placed.closed p)
  have reading (i : Fin n) : Fin.cast (Nat.add_zero n) (Fin.castAdd 0 i) = i := by
    ext
    rfl
  simpa only [reading] using both

theorem Placed.length (ok : S.Placed f) (v w : Word S.A n) :
    (f v).length = (f w).length ∧ n*S.length ≤ (f v).length := by
  induction ok with
  | closed p => simp
  | free => simp
  | @join k l m f g count _ _ left right =>
    let x (z : Word S.A m) := fun i => z (Fin.cast count (Fin.castAdd l i))
    let y (z : Word S.A m) := fun i => z (Fin.cast count (Fin.natAdd k i))
    simp only [List.length_append]
    change (f (x v)).length + (g (y v)).length =
        (f (x w)).length + (g (y w)).length ∧ m*S.length ≤
          (f (x v)).length + (g (y v)).length
    obtain ⟨f_eq,f_bound⟩ := left (x v) (x w)
    obtain ⟨g_eq,g_bound⟩ := right (y v) (y w)
    exact ⟨congrArg₂ Nat.add f_eq g_eq,
      (congrArg (· * S.length) count.symm).le.trans
        ((Nat.add_mul _ _ _).le.trans (Nat.add_le_add f_bound g_bound))⟩


end Deck
variable {d l k m : ℕ} {S : Deck A}

structure Division (S : Deck A) (f : Word S.A l → List A) (j : Fin l) where
  pre : Word S.A l → List A
  post : Word S.A l → List A
  split : ∀ w, f w = ((pre w) ++ (S.letter (w j))) ++ (post w)
  before : ∀ w v, (∀ i < j, w i = v i) → pre w = pre v
  after : ∀ w v, (∀ i > j, w i = v i) → post w = post v

theorem divide {f : Word S.A l → List A} (h : S.Placed f) (j : Fin l) :
    Nonempty (Division S f j) := by
  induction h with
  | closed => exact Fin.elim0 j
  | free =>
    refine ⟨fun _ => [],fun _ => [],?_,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    intro w
    rw [List.nil_append,List.append_nil,Subsingleton.elim j 0]
  | @join k l m f g count _ _ ih₁ ih₂ =>
    subst m
    let a (w : Word S.A (k+l)) := fun i => w (Fin.castAdd l i)
    let b (w : Word S.A (k+l)) := fun i => w (Fin.natAdd k i)
    have apart (i : Fin k) (j : Fin l) : Fin.castAdd l i < Fin.natAdd k j := by
      change i.val < k+j.val
      omega
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · obtain ⟨u⟩ := ih₁ i
      refine ⟨fun w => u.pre (a w),fun w => (u.post (a w)) ++ (g (b w)),?_,?_,?_⟩
      · intro w
        change (f (a w)) ++ (g (b w)) = _
        rw [u.split,List.append_assoc]
      · exact fun w v eq => u.before (a w) (a v) (fun t ht => eq (Fin.castAdd l t) ht)
      intro w v eq
      have same : b w = b v := funext fun t => eq _ (apart _ _)
      dsimp only
      rw [u.after (a w) (a v) (fun t ht => eq (Fin.castAdd l t) ht),same]
    obtain ⟨u⟩ := ih₂ j
    refine ⟨fun w => (f (a w)) ++ (u.pre (b w)),fun w => u.post (b w),?_,?_,?_⟩
    · intro w
      change (f (a w)) ++ (g (b w)) = _
      rw [u.split,←List.append_assoc,←List.append_assoc]
    · intro w v eq
      have same : a w = a v := funext fun t => eq _ (apart _ _)
      have pre := u.before (b w) (b v) fun t ht =>
        eq (Fin.natAdd k t) (show k+t.val < k+j.val from Nat.add_lt_add_left ht k)
      dsimp only
      rw [same,pre]
    exact fun w v eq => u.after (b w) (b v) fun t ht =>
      eq (Fin.natAdd k t) (show k+j.val < k+t.val from Nat.add_lt_add_left ht k)


end CutOverlaps.History.Sets.Shield
