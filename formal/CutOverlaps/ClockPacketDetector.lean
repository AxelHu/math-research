import CutOverlaps.ClockPacketReadout

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {l L : ℕ} {e γ β : ℝ} {P Q : Piece G}

def detector (r : Original G q) (P Q : Piece G) (L : ℕ) (e γ : ℝ)
    (h : Word q.A m → ℤ → ℝ) (w : Word q.A m) :=
  ∃ R : ℝ → ℝ, (∀ i, h w i ∈ Icc 0 1) ∧
    Integrable (fun x => R (q.output x)) q.paths ∧
    (successful r m L e γ P Q).indicator (fun _ => γ) w ≤
      (∫ x, R (q.output x) ∂q.paths) ∧
    ∀ x ∈ Line.segment, ∀ y z : ℝ, |y-shifted P r w x| ≤ e → |z-shifted Q r w x| ≤ e →
      R x ≤ h w (digit L 0 z) - h w (digit L 0 y)

theorem detectors (r : Original G q) (P Q : Piece G) (m L : ℕ) (e γ : ℝ) :
    ∃ h : Word q.A m → ℤ → ℝ, ∀ w, detector r P Q L e γ h w := by
  let T := successful r m L e γ P Q
  have one (w : Word q.A m) : ∃ f : ℤ → ℝ, detector r P Q L e γ (fun _ => f) w := by
    by_cases hw : w ∈ T
    · obtain ⟨f,R,good,it,mean,obs⟩ := show Responds q _ _ _ _ _ from hw
      refine ⟨f,R,good,it,?_,obs⟩
      rwa [Set.indicator_of_mem hw]
    refine ⟨fun _ => 0,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,integrable_const _,?_,?_⟩
    · rw [Set.indicator_of_notMem hw,integral_zero]
    intros
    exact (sub_zero _).ge
  choose h ok using one
  exact ⟨h,ok⟩

def closeTo (r : Original G q) (l : ℕ) (P : Piece G) (e : ℝ) (x : Path q.A) :=
  ∀ y ∈ Line.segment, |line (r.path l x) y - line P y| ≤ e

theorem closeTo.append {x : Path q.A} (hit : closeTo r l P e x)
    (w : Word q.A m) (y : ℝ) (hy : y ∈ Line.segment) :
    |shifted (r.path l x) r w y - shifted P r w y| ≤ e := by
  rw [shifted,shifted,line_join _ _ hy,line_join _ _ hy]
  exact hit _ (line_maps _ hy)

end DistinctPressure.PacketGain.Clock
