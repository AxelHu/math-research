import CutOverlaps.HistoryVarTrace

/-! A synchronization message identifies the current guard and
linear part. Exact coincidence against an eligible suffix then forces
the raw intercept to agree. No equality of spellings is required. -/

noncomputable section
open Set Filter Topology MeasureTheory
open MobiusOverlaps.Cuts (Word Path block)
open scoped Classical InnerProductSpace
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module Guard

variable {A B : Type*} {q : Frame A} {w u : List A}
    {K : Set ℂ} {V : Submodule ℝ ℂ} {n m : ℕ} {r : Schedule A}

variable [Fintype A] {G : Set Index} {Y : Type*} {tag : B → Y}
    {x : B → Index} {W : B → List A}

def wrapped (r : Schedule A) (x : B → Index) (W : B → List A) (i : B) :=
  r.wrap (x i) (W i)

structure Channels (r : Schedule A) (q : Frame A) (G : Set Index)
    (x : B → Index) (W : B → List A) (tag : B → Y) : Prop where
  eligible : ∀ i, x i ∈ G
  admitted : ∀ i, W i ∈ r.W (x i).2
  sync : ∀ i j, tag i = tag j →
    x i = x j ∧ lin q (W i) = lin q (W j) ∧
      (r.clash q G (x i) (W i) (W j) → shift q (W i) = shift q (W j))

namespace Channels

theorem diff (h : Channels r q G x W tag) (live : ∀ i, wrapped r x W i ≠ [])
    {v w : Path B} (e : tag (v 0) = tag (w 0)) (n : ℕ) :
    let a := frame q (wrapped r x W) live
    trace a (n+1) v 0 - trace a (n+1) w 0 =
      r.step q (x (v 0)) (W (v 0)) (W (w 0))
        (trace a n (MobiusOverlaps.Cuts.shift 1 v) 0 -
          trace a n (MobiusOverlaps.Cuts.shift 1 w) 0) := by
  obtain ⟨index,slope,_⟩ := h.sync _ _ e
  dsimp only
  rw [trace_start,trace_start,frame_map,frame_map,wrapped,wrapped,←index]
  exact r.step_diff q slope _ _ _

theorem path (h : Channels r q G x W tag) (live : ∀ i, wrapped r x W i ≠ [])
    (n : ℕ) (v w : Path B) (same : tag ∘ block 0 n v = tag ∘ block 0 n w) :
    let a := frame q (wrapped r x W) live
    let d := trace a n v 0 - trace a n w 0
    r.Suffix q G d ∧ (d = 0 →
      (shift q ∘ W) ∘ block 0 n v = (shift q ∘ W) ∘ block 0 n w) := by
  induction n generalizing v w with
  | zero =>
    simp only [trace,multiply,sub_self]
    exact ⟨.nil,fun _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let σ := MobiusOverlaps.Cuts.shift (A := B) 1
    have front : tag (v 0) = tag (w 0) := by simpa [block] using congrFun same 0
    have back (v : Path B) (i : Fin n) :
        block 0 (n+1) v i.succ = block 0 n (σ v) i := by
      simp [σ,block,MobiusOverlaps.Cuts.shift]
    have tail : tag ∘ block 0 n (σ v) = tag ∘ block 0 n (σ w) := by
      funext i
      simp only [Function.comp_apply,←back]
      exact congrFun same i.succ
    obtain ⟨suffix,read⟩ := ih _ _ tail
    dsimp only
    rw [h.diff live front]
    have allowed : W (w 0) ∈ r.W (x (v 0)).2 := by
      rw [(h.sync _ _ front).1]
      exact h.admitted _
    refine ⟨.cons (h.eligible _) (h.admitted _) allowed suffix,?_⟩
    intro hit
    have first := (h.sync _ _ front).2.2 ⟨_,suffix,hit⟩
    rw [Schedule.step,first,sub_self,zero_add] at hit
    have last := read ((mul_eq_zero.mp ((mul_eq_zero.mp hit).resolve_left (nonzero _ _))).resolve_left
      (mul_ne_zero (nonzero _ _) (nonzero _ _)))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [block] using first
    simp only [Function.comp_apply,back]
    exact congrFun last j

end Channels

end CutOverlaps.History.Sets.Variation
