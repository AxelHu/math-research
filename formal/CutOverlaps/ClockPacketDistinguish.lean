import CutOverlaps.ClockPacketFocus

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

variable {k t v j n b a w : ℕ} {B : ℝ} {z : Fin d → ℝ} {u : ℝ}

variable {c N L₀ : ℕ} {T : Set (Path q.A)} {η : ℝ}

theorem Focus.step {F i₀ i₁ : ℕ} (focus : Focus r z B u β m b F)
    (size : ∀ i, n ≤ (r.piece i).length) (loc : ∀ i, z i ∈ Line.segment)
    (acc : Accurate G z B (t*n) w) (coarse : Band q (k+t) i₀ i₁ T)
    (room : i₁ + F ≤ v) (enough : v + F ≤ L) (scale : v+(b+a) ≤ w)
    (fine : B*period (b+a) ≤ u/8) :
    Distinguishes q.paths (view q (k+t) m L) (tier q k t j z v)
      (tier q k t j z (v+(b+a))) T (samples q (k+t) z) (v+b) β := by
  intro A ha C same pa pc i split
  have high : (r.path (k+t) A).cost + (F:ℝ) ≤ v := by
    have right := Nat.cast_le (α := ℝ) |>.mpr room
    rw [Nat.cast_add] at right
    exact (add_le_add (coarse.limit r ha) le_rfl).trans right
  obtain ⟨cap,lip⟩ := accurate r size loc acc (show v ≤ w by omega) same
  unfold samples at split
  rw [path_eval r _ _ (loc i),path_eval r _ C (loc i)] at split
  obtain ⟨γ,mass⟩ := focus v L enough _ _ high i split (cap _ (loc i)) lip
  have small : B*period (v+(b+a)) ≤ u*period v/8 := by
    rw [split_period]
    linarith only [mul_le_mul_of_nonneg_right fine (period_pos v).le]
  have close (x y : Path q.A) (h : y ∈ (tier q k t j z (v+(b+a))).atPoint x) :
      closeTo r (k+t) (r.path (k+t) x) (u*period v/8) y :=
    fun p hp => ((accurate r size loc acc scale h).1 p hp).trans small
  exact resolve (tier_known q k t j z (v+(b+a)))
    (Cells.finite _ |>.mem_toFinset.mpr (Set.mem_range_self A))
    (Cells.finite _ |>.mem_toFinset.mpr (Set.mem_range_self C)) pa pc (close A) (close C) mass

end DistinctPressure.PacketGain.Clock
