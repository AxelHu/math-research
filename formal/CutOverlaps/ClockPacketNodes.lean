import CutOverlaps.ClockPacketDial

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

theorem anchor_step (G : Generators σ) (f : σ) (n : ℕ) (hx : x ∈ Line.segment) :
    line (anchor G f (n+1)) x = G.map f (line (anchor G f n) x) := by
  rw [line_apply _ hx,line_apply _ hx]
  change ((G.letter f ^ (n+1) • (⟨x,hx⟩ : unitInterval) : unitInterval) : ℝ) = _
  rw [pow_succ',mul_smul]
  rfl

theorem fixes (hx : x ∈ Line.segment) (fixed : G.map f x = x) (n : ℕ) :
    line (anchor G f n) x = x := by
  induction n with
  | zero => rw [line_apply _ hx]; rfl
  | succ n ih => rw [anchor_step _ _ _ hx,ih,fixed]

def nodes (G : Generators σ) (f : σ) (x : ℝ) (d : ℕ) (i : Fin d) :=
  line (anchor G f i.val) x

theorem sampling (an : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment)
    (moves : ¬ ∃ x ∈ unitInterval, G.map f x = x ∧ G.map g x = x) :
    ∃ x ∈ Line.segment, G.map g x = x ∧ ∀ d, Function.Injective (nodes G f x d) := by
  obtain ⟨x,hx,gx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (an g).continuousOn zero_le_one (G.mapsTo g)
  obtain ⟨y,hy,fy⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (an f).continuousOn zero_le_one (G.mapsTo f)
  have ne : x ≠ y := by
    intro eq
    exact moves ⟨x,hx,by rw [eq]; exact fy.eq,gx.eq⟩
  let a := fun n => line (anchor G f n) x
  have strict : StrictAnti (fun n => |a n-y|) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have pos := (mul_pos (pow_pos G.lo_pos _) (abs_pos.mpr (sub_ne_zero.mpr ne))).trans_le
      (bounds (anchor G f n) hx hy).1
    rw [fixes hy fy.eq n] at pos
    have u := G.upper f ⟨a n,line_maps _ hx⟩ ⟨y,hy⟩
    change dist (G.map f (a n)) (G.map f y) ≤ G.hi * dist (a n) y at u
    rw [fy.eq,Real.dist_eq,Real.dist_eq] at u
    change |line (anchor G f (n+1)) x-y| < _
    rw [anchor_step _ _ _ hx]
    exact u.trans_lt (mul_lt_of_lt_one_left pos G.hi_lt)
  exact ⟨x,hx,gx.eq,fun _ _ _ eq => Fin.ext (strict.injective (congrArg (fun t => |t-y|) eq))⟩

end DistinctPressure.PacketGain.Clock
