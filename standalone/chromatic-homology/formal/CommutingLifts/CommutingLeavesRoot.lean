module
public import CommutingLifts.CommutingLeavesDualNumbers

/-!
# Re-rooting arbitrary monomials in the integral Killing module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

inductive Word where
  | leaf (i : Node)
  | fork (u v : Word)

namespace Word

def val : Word → Hub
  | leaf i => letter Commuting i
  | fork u v => ⁅val u,val v⁆

def count : Word → Node → ℕ
  | leaf i, j => if i=j then 1 else 0
  | fork u v, j => count u j + count v j

theorem reroot {v : Word} (h : v.count .tip = 1) (u : Word) :
    ∃ w : Word, (∀ i, w.count i + (leaf .tip).count i = u.count i + v.count i) ∧
      pair u.val v.val = pair w.val C := by
  induction v generalizing u with
  | leaf i =>
    cases i <;> simp [count] at h
    exact ⟨u, fun _ => rfl,rfl⟩
  | fork a b ha hb =>
    simp only [count] at h
    by_cases h₁ : b.count .tip = 1
    · obtain ⟨w,hw,hw'⟩ := hb h₁ (fork u a)
      refine ⟨w, ?_, ?_⟩
      · intro i
        rw [hw]
        simp [count, Nat.add_assoc]
      · rw [val, ← invariant]
        exact hw'
    · obtain ⟨w,hw,hw'⟩ := ha (by omega) (fork b u)
      refine ⟨w, ?_, ?_⟩
      · intro i
        rw [hw]
        simp only [count]
        omega
      · rw [val, ← invariant, symmetric, ← invariant]
        exact hw'

theorem centre_only (w : Word) (r : w.count .red = 0)
    (b : w.count .blue = 0) (c : w.count .tip = 0) :
    w.val = 0 ∨ w.val = X ∧ w.count .centre = 1 := by
  induction w with
  | leaf i =>
    cases i <;> simp [count] at r b c
    exact .inr ⟨rfl,rfl⟩
  | fork u v hu hv =>
    simp only [count, Nat.add_eq_zero_iff] at r b c
    left
    rw [val]
    rcases hu r.1 b.1 c.1 with h|⟨h,_⟩
    · rw [h, zero_lie]
    rcases hv r.2 b.2 c.2 with e|⟨e,_⟩
    · rw [e, lie_zero]
    rw [h,e,lie_self]

def oneLetter (w : Word) (y : Hub) : Prop :=
  ∃ k : ℤ, w.val = k • raised X y (w.count .centre)

theorem one_left {u v : Word} {y : Hub}
    (hu : u.val = 0 ∨ u.val = X ∧ u.count .centre = 1) (hv : v.oneLetter y) :
    (fork u v).oneLetter y := by
  obtain ⟨k,h⟩ := hv
  rcases hu with hu|⟨hu,hc⟩
  · exact ⟨0, by rw [val, hu, zero_lie, zero_smul]⟩
  exact ⟨k, by rw [val, hu, h, lie_zsmul, count, hc, Nat.add_comm, raised]⟩

theorem flip_one {u v : Word} {y : Hub} (h : (fork u v).oneLetter y) :
    (fork v u).oneLetter y := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [val, ← lie_skew, neg_smul, ← val, hk, count, count, Nat.add_comm]

theorem red_only (w : Word) (r : w.count .red = 1)
    (b : w.count .blue = 0) (c : w.count .tip = 0) : w.oneLetter A := by
  induction w with
  | leaf i =>
    cases i <;> simp [count] at r
    exact ⟨1, by rw [one_smul]; rfl⟩
  | fork u v hu hv =>
    simp only [count, Nat.add_eq_zero_iff] at r b c
    by_cases h : u.count .red = 0
    · exact one_left (u.centre_only h b.1 c.1) (hv (by omega) b.2 c.2)
    exact flip_one (one_left (v.centre_only (by omega) b.2 c.2) (hu (by omega) b.1 c.1))

theorem blue_only (w : Word) (r : w.count .red = 0)
    (b : w.count .blue = 1) (c : w.count .tip = 0) : w.oneLetter B := by
  induction w with
  | leaf i =>
    cases i <;> simp [count] at b
    exact ⟨1, by rw [one_smul]; rfl⟩
  | fork u v hu hv =>
    simp only [count, Nat.add_eq_zero_iff] at r b c
    by_cases h : u.count .blue = 0
    · exact one_left (u.centre_only r.1 h c.1) (hv r.2 (by omega) c.2)
    exact flip_one (one_left (v.centre_only r.2 (by omega) c.2) (hu r.1 (by omega) c.1))

end Word

end CommutingLeaves

end
end CommutingLifts
