import CutOverlaps.HistoryVarChannels

/-! Quotient-map decoding also applies on a disjoint union of
alphabets. The two alphabets may use unrelated block lengths. -/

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

omit [Fintype A] in
theorem projected_frame (real : q.real) (live : ∀ i, W i ≠ []) (V : Submodule ℝ ℂ) :
    project (frame q W live) V = frame (project q V) W live := by
  have eq : (fun i => shift (project q V) (W i)) =
      (fun i => Vᗮ.starProjection (shift q (W i))) :=
    funext fun i => project_shift real _ _
  unfold project frame
  congr 1
  exact eq.symm

namespace Channels

theorem recover (real : q.real) (h : Channels r (project q V) G x W tag)
    (live : ∀ i, wrapped r x W i ≠ []) :
    let d := frame q (wrapped r x W) live
    Recovers (onQuotient d.factor d.b V) tag (view q V ∘ W) := by
  intro d n v w eq same
  have e := project_eq (frame_real live real) eq
  rw [projected_frame real] at e
  have intercept := (h.path live n v w same).2 (sub_eq_zero.mpr e)
  funext i
  exact Prod.ext (h.sync _ _ (congrFun same i)).2.1 (congrFun intercept i)

variable {C Z : Type*} {tag' : C → Z} {x' : C → Index} {W' : C → List A}

theorem sum (h : Channels r q G x W tag) (j : Channels r q G x' W' tag') :
    Channels r q G (Sum.elim x x') (Sum.elim W W') (Sum.map tag tag') where
  eligible := Sum.rec h.eligible j.eligible
  admitted := Sum.rec h.admitted j.admitted
  sync i k := by
    cases i <;> cases k
    · exact fun e => h.sync _ _ (Sum.inl.inj e)
    · simp
    · simp
    · exact fun e => j.sync _ _ (Sum.inr.inj e)

end Channels

end CutOverlaps.History.Sets.Variation
