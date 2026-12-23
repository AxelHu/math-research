import CutOverlaps.PlaceSelectShieldPattern

/-! Equal lengths, telescoping precision and the strict order of all
revealed and unrevealed letters. -/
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
omit [Fintype A] [Nonempty A]
theorem app (u v : List A) (x : ℂ) : run (u ++ v) x = run u (run v x) := by
  rw [RealMultipliers.word_append]
  rfl

variable {d l k m : ℕ} {S : Deck A}
open CollisionSum
namespace Pattern
variable (h : Pattern S d l) (a b : Fin d → List A) (w : Row (Word S.A l) d)

theorem lengths (same : ∀ i, (a i).length = (b i).length) (n : ℕ) (len : n ≤ d) :
    (start (h.step a w) n).length = (start (h.step b w) n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start_next (h.step a w) ⟨n,len⟩,start_next (h.step b w) ⟨n,len⟩]
    simp only [List.length_append,step,ih (by omega),same]

theorem sent_eq (same : ∀ i, (a i).length = (b i).length) (i : Fin d) :
    (h.sent a w i).length = (h.sent b w i).length := by
  simp only [sent,incoming,List.length_append,h.lengths a b w same _ i.isLt.le,same]

variable (r : Context φ I)
include r

theorem weak (p : List A) {x y : ℂ} (hx : x ∈ I) (hy : y ∈ I) :
    dist (run p x) (run p y) ≤ dist x y := by
  induction p generalizing x y with
  | nil => exact le_rfl
  | cons j p ih =>
    exact (r.system.weak j (r.local_in (r.keep p hx)) (r.local_in (r.keep p hy))).trans (ih hx hy)

theorem approximate {ε : ℝ}
    (near : ∀ i, ∀ x ∈ I, dist (run (a i) x) (run (b i) x) ≤ ε)
    (n : ℕ) (len : n ≤ d) (x : ℂ) (hx : x ∈ I) :
    dist (run (start (h.step a w) n) x) (run (start (h.step b w) n) x) ≤ n*ε := by
  induction n generalizing x with
  | zero => simp [start_zero]
  | succ n ih =>
    let i : Fin d := ⟨n,len⟩
    have step_close : dist (run (h.step a w i) x) (run (h.step b w i) x) ≤ ε := by
      simp only [step,app]
      have y := r.keep (h.guard i (w i)) hx
      exact (weak r (h.outer i) (r.keep _ y) (r.keep _ y)).trans (near i _ y)
    rw [start_next _ i,start_next _ i,app,app,Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle _ (run (start (h.step b w) n) (run (h.step a w i) x)) _).trans
      (add_le_add (ih (by omega) _ (r.keep _ hx))
        ((weak r _ (r.keep _ hx) (r.keep _ hx)).trans step_close))

theorem sent_close {ε : ℝ} (hn : 0 ≤ ε)
    (near : ∀ i, ∀ x ∈ I, dist (run (a i) x) (run (b i) x) ≤ ε)
    (i : Fin d) (x : ℂ) (hx : x ∈ I) :
    dist (run (h.sent a w i) x) (run (h.sent b w i) x) ≤ d*ε := by
  have le : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  have eq := h.approximate a b w r near _ i.isLt.le _ (r.keep (h.outer i) (r.keep (a i) hx))
  have cmp := (weak r (h.incoming b w i) (r.keep (a i) hx) (r.keep (b i) hx)).trans (near i x hx)
  rw [sent,sent,app,app]
  apply (dist_triangle _ (run (h.incoming b w i) (run (a i) x)) _).trans
  rw [incoming,incoming,app,app,app]
  rw [incoming,app,app] at cmp
  refine (add_le_add eq cmp).trans ?_
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right le hn

end Pattern

namespace Pattern
variable {r : Context φ I} (z : r.Reserve) (h : Pattern z.S d l)
    (a b : Fin d → List A) (w : Row (Word z.S.A l) d)
local notation "E" => z.positions d l

theorem past_read (i : Fin d) (j : Fin l) (t : Division z.S (h.guard i) j)
    (x : Row (Word z.S.A l) d)
    (eq : ∀ p < toLex (i,j), E w p = E x p) :
    h.past a w i t = h.past a x i t := by
  have all (b : Fin d) (lt : b < i) : w b = x b :=
    funext fun u => eq (toLex (b,u)) (Prod.Lex.left _ _ lt)
  have this := t.before (w i) (x i) fun u lt => eq (toLex (i,u)) (Prod.Lex.right _ lt)
  have early : start (h.step a w) i.val = start (h.step a x) i.val := by
    apply start_same i
    intro b lt
    rw [step,step,all b lt]
  rw [past,past,sent,sent,incoming,incoming,early,this]

theorem future_read (i : Fin d) (j : Fin l) (t : Division z.S (h.guard i) j)
    (x : Row (Word z.S.A l) d)
    (eq : ∀ p > toLex (i,j), E w p = E x p) :
    h.future a w i t = h.future a x i t := by
  have all (b : Fin d) (lt : b > i) : w b = x b :=
    funext fun u => eq (toLex (b,u)) (Prod.Lex.left _ _ lt)
  have this := t.after (w i) (x i) fun u lt => eq (toLex (i,u)) (Prod.Lex.right _ lt)
  have late : h.tail a w i = h.tail a x i := by
    apply rest_same i
    intro b lt
    rw [step,step,all b lt]
  rw [future,future,late,this]

end Pattern

end CutOverlaps.History.Sets.Shield
