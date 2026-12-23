import CutOverlaps.HistoryScanSelect

/-! From a clock response to the information separator used
by the abstract multi-tier estimate. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable {i₀ i₁ : ℕ} {T : Set (Path q.R)}

theorem Focus.step [Fintype A] (p : Normal F K D I V i r)
    (focus : Focus q φ I z B e β m H)
    (size : ∀ a, n ≤ (q.word a).length)
    (acc : Accurate φ I z B (t*n) w) (coarse : Band q φ I (k+t) i₀ i₁ T)
    (room : i₁ + H ≤ v) (enough : v+b + H ≤ L) (scale : v+(b+a) ≤ w)
    (pb : 0 < B) (fine : B*period a ≤ e) :
    Clock.Distinguishes q.paths (view q p (k+t) m L) (tier q φ k t j z v)
      (tier q φ k t j z (v+(b+a))) T (samples q φ (k+t) z) (v+b) β := by
  intro x hx y same px py i split
  obtain ⟨u,lo,hi,val,o,sp⟩ :=
    select _ ((inspected q φ _ _ _ _ _).range same) ⟨i,split⟩
  have high : Frame.charge φ (stem q (k+t) x) + (H:ℝ) ≤ u := by
    have right := Nat.cast_le (α := ℝ) |>.mpr (room.trans lo)
    rw [Nat.cast_add] at right
    exact (add_le_add (coarse.limit p hx) le_rfl).trans right
  have cap := acc.compare size (show u ≤ w by omega) same.1 val
  have gap : period u / 2 ≤ dist (W (stem q (k+t) y) (z (slot d o).2))
      (W (stem q (k+t) x) (z (slot d o).2)) := by
    rw [dist_comm]
    exact sp.trans (plane_dist _ _ _)
  obtain ⟨γ,mass⟩ := focus (offset q p) u L (by omega) _ _ high cap _ gap
  have small : B*period (v+(b+a)) ≤ e*period u := by
    refine (mul_le_mul_of_nonneg_left (Jet.anti (show u+a ≤ v+(b+a) by omega)) pb.le).trans ?_
    rw [Clock.split_period,mul_comm (period u),←mul_assoc]
    exact mul_le_mul_of_nonneg_right fine (period_pos _).le
  have close (a₀ b₀ : Path q.R) (h : b₀ ∈ (tier q φ k t j z (v+(b+a))).atPoint a₀) :
      closeTo q (φ := φ) (I := I) (k+t) (stem q (k+t) a₀) (e*period u) b₀ :=
    fun c hc => ((acc.same size scale h).1 c hc).trans small
  exact resolve (tier_known q φ k t j z (v+(b+a)))
    (Cells.finite _ |>.mem_toFinset.mpr (Set.mem_range_self x))
    (Cells.finite _ |>.mem_toFinset.mpr (Set.mem_range_self y)) px py (close x) (close y) mass

end CutOverlaps.History.Sets.Scan
