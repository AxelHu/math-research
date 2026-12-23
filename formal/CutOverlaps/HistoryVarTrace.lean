import CutOverlaps.HistoryVarFrame

/-! Translate the arithmetic first-difference test to the actual
exact map on the quotient. Side messages supply the linear factors. -/

noncomputable section
open Set Filter Topology MeasureTheory
open MobiusOverlaps.Cuts (Word Path block)
open scoped Classical InnerProductSpace
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module Guard

variable {A B : Type*} {q : Frame A} {w u : List A} {x : Index}
    {K : Set ℂ} {V : Submodule ℝ ℂ} {n m : ℕ} {r : Schedule A}

def trace (q : Frame A) (n : ℕ) (w : Path A) : Function.End ℂ :=
  multiply (fun i => (q.map i : Function.End ℂ)) n w

theorem trace_start (q : Frame A) (n : ℕ) (w : Path A) (z : ℂ) :
    trace q (n+1) w z = q.map (w 0) (trace q n (MobiusOverlaps.Cuts.shift 1 w) z) := by
  rw [trace,Nat.add_comm,multiply_add]
  rfl

theorem trace_list (q : Frame A) (n : ℕ) (w : Path A) (z : ℂ) :
    trace q n w z = RealMultipliers.word q.map (List.ofFn (block 0 n w)) z := by
  rw [←composed_word]
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih (q.map (w n) z)

theorem affine_eq (real : q.real) : Variation.affine q.factor q.b =
    (fun i => (q.map i : Function.End ℂ)) := by
  funext i z
  change q.factor i • z + q.b i = q.a i * z + q.b i
  rw [Complex.real_smul,q.signed real]

theorem projects (real : q.real) (V : Submodule ℝ ℂ) (n : ℕ) (w : Path A) (z : ℂ) :
    trace (project q V) n w (Vᗮ.starProjection z) = Vᗮ.starProjection (trace q n w z) := by
  rw [trace_list,trace_list,Guard.affine,Guard.affine,map_add,projected_lin,project_shift real,
    project_mul V (signed q real _)]

theorem hidden {z : ℂ} : Vᗮ.starProjection z = 0 ↔ z ∈ V := by
  refine ⟨fun h => ?_,fun h => Submodule.starProjection_orthogonal_apply_eq_zero h⟩
  have e := V.starProjection_add_starProjection_orthogonal z
  rw [h,add_zero] at e
  exact e ▸ V.starProjection_apply_mem z

theorem project_eq (real : q.real) {v w : Path A}
    (h : multiply (onQuotient q.factor q.b V) n v =
      multiply (onQuotient q.factor q.b V) n w) :
    trace (project q V) n v 0 = trace (project q V) n w 0 := by
  have eq := congrFun h (V.mkQ 0)
  rw [through,through,affine_eq real,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq] at eq
  have small := (hidden (V := V)).mpr eq
  change Vᗮ.starProjection (trace q n v 0 - trace q n w 0) = 0 at small
  rwa [map_sub,sub_eq_zero,←projects real,←projects real,map_zero] at small

def view (q : Frame A) (V : Submodule ℝ ℂ) (w : List A) :=
  (lin q w,shift (project q V) w)

theorem view_equal (real : q.real) {v w : Path A}
    (h : view q V (List.ofFn (block 0 n v)) = view q V (List.ofFn (block 0 n w))) :
    multiply (onQuotient q.factor q.b V) n v = multiply (onQuotient q.factor q.b V) n w := by
  funext y
  obtain ⟨z,rfl⟩ := V.mkQ_surjective y
  rw [through,through,affine_eq real,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq,←hidden,map_sub,sub_eq_zero]
  simp only [view,Prod.mk.injEq] at h
  change Vᗮ.starProjection (trace q n v z) = Vᗮ.starProjection (trace q n w z)
  rw [←projects real,←projects real,trace_list,trace_list,Guard.affine,Guard.affine,
    projected_lin,projected_lin,h.1,h.2]

end CutOverlaps.History.Sets.Variation
