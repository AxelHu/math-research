import CutOverlaps.PacketGainTraceSets

/-! Isolate one free word in any ordered placement. The two
surrounding products use only the respective strict half of
the free choices, even with empty fixed gaps. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

variable {d l k m : ℕ} {S : SlotLaw G}

structure Division (S : SlotLaw G) (f : Word S.A l → Piece G) (j : Fin l) where
  pre : Word S.A l → Piece G
  post : Word S.A l → Piece G
  split : ∀ w, f w = ((pre w).join (S.letter (w j))).join (post w)
  before : ∀ w v, (∀ i < j, w i = v i) → pre w = pre v
  after : ∀ w v, (∀ i > j, w i = v i) → post w = post v

theorem divide {f : Word S.A l → Piece G} (h : S.Placed f) (j : Fin l) :
    Nonempty (Division S f j) := by
  induction h with
  | closed => exact Fin.elim0 j
  | free =>
    refine ⟨fun _ => Piece.empty G,fun _ => Piece.empty G,?_,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    intro w
    rw [Piece.empty_left,Piece.empty_right,Subsingleton.elim j 0]
  | @join k l m f g count _ _ ih₁ ih₂ =>
    subst m
    let a (w : Word S.A (k+l)) := fun i => w (Fin.castAdd l i)
    let b (w : Word S.A (k+l)) := fun i => w (Fin.natAdd k i)
    have apart (i : Fin k) (j : Fin l) : Fin.castAdd l i < Fin.natAdd k j := by
      change i.val < k+j.val
      omega
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · obtain ⟨u⟩ := ih₁ i
      refine ⟨fun w => u.pre (a w),fun w => (u.post (a w)).join (g (b w)),?_,?_,?_⟩
      · intro w
        change (f (a w)).join (g (b w)) = _
        rw [u.split,Piece.join_assoc]
      · exact fun w v eq => u.before (a w) (a v) (fun t ht => eq (Fin.castAdd l t) ht)
      intro w v eq
      have same : b w = b v := funext fun t => eq _ (apart _ _)
      dsimp only
      rw [u.after (a w) (a v) (fun t ht => eq (Fin.castAdd l t) ht),same]
    obtain ⟨u⟩ := ih₂ j
    refine ⟨fun w => (f (a w)).join (u.pre (b w)),fun w => u.post (b w),?_,?_,?_⟩
    · intro w
      change (f (a w)).join (g (b w)) = _
      rw [u.split,←Piece.join_assoc,←Piece.join_assoc]
    · intro w v eq
      have same : a w = a v := funext fun t => eq _ (apart _ _)
      have pre := u.before (b w) (b v) fun t ht =>
        eq (Fin.natAdd k t) (show k+t.val < k+j.val from Nat.add_lt_add_left ht k)
      dsimp only
      rw [same,pre]
    exact fun w v eq => u.after (b w) (b v) fun t ht =>
      eq (Fin.natAdd k t) (show k+j.val < k+t.val from Nat.add_lt_add_left ht k)

end DistinctPressure.PacketGain.Guarding
