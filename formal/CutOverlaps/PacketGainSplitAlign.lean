import CutOverlaps.PacketGainSplitPattern

/-! Length invariance and accumulated error when replacing
targets. Common fillers have no effect on the cost. -/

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
open CollisionSum
namespace Pattern
variable (h : Pattern S d l) (a b : Fin d → Piece G) (w : Row (Word S.A l) d)

theorem lengths (same : ∀ i, (a i).length = (b i).length) (n : ℕ) (len : n ≤ d) :
    (start (h.step a w) n).length = (start (h.step b w) n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start_next (h.step a w) ⟨n,len⟩,start_next (h.step b w) ⟨n,len⟩]
    have step_len (p q : Piece G) : (p.join q).length = p.length + q.length := rfl
    simp only [step_len,step,ih (by omega),same]

theorem sent_eq (same : ∀ i, (a i).length = (b i).length) (i : Fin d) :
    (h.sent a w i).length = (h.sent b w i).length := by
  have step_len (p q : Piece G) : (p.join q).length = p.length + q.length := rfl
  simp only [sent,incoming,step_len,h.lengths a b w same _ i.isLt.le,same]

variable (r : Atlas G)
include r

theorem weak (p : Piece G) (x y : unitInterval) :
    dist (p.act x) (p.act y) ≤ dist x y := by
  have sub := r.domain.sub.trans (r.embed.trans r.system.sub)
  have low : dist (r.read p x) (r.read p y) ≤ dist (x.val:ℂ) (y.val:ℂ) :=
    History.nonexpanding r.system _ _ (sub (r.line x)) (sub (r.line y))
  rwa [r.trace_at,r.trace_at,Complex.isometry_ofReal.dist_eq,Complex.isometry_ofReal.dist_eq] at low

theorem approximate {ε : ℝ}
    (near : ∀ i x, dist ((a i).act x) ((b i).act x) ≤ ε)
    (n : ℕ) (len : n ≤ d) (x : unitInterval) :
    dist ((start (h.step a w) n).act x) ((start (h.step b w) n).act x) ≤ n*ε := by
  induction n generalizing x with
  | zero => simp [start_zero]
  | succ n ih =>
    let i : Fin d := ⟨n,len⟩
    have step_close : dist ((h.step a w i).act x) ((h.step b w i).act x) ≤ ε :=
      (weak r (h.outer i) _ _).trans (near i ((h.guard i (w i)).act x))
    rw [start_next _ i,start_next _ i,Piece.join_act,Piece.join_act,
      Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle _ ((start (h.step b w) n).act ((h.step a w i).act x)) _).trans
      (add_le_add (ih (by omega) _) ((weak r _ _ _).trans step_close))

theorem sent_close {ε : ℝ} (hn : 0 ≤ ε)
    (near : ∀ i x, dist ((a i).act x) ((b i).act x) ≤ ε)
    (i : Fin d) (x : unitInterval) :
    dist ((h.sent a w i).act x) ((h.sent b w i).act x) ≤ d*ε := by
  have le : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  have eq := h.approximate a b w r near _ i.isLt.le ((h.outer i).act ((a i).act x))
  have cmp := (weak r (h.incoming b w i) _ _).trans (near i x)
  apply (dist_triangle _ ((h.incoming b w i).act ((a i).act x)) _).trans
  refine (add_le_add eq cmp).trans ?_
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right le hn

end Pattern
end DistinctPressure.PacketGain.Guarding
