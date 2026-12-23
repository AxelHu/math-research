import CutOverlaps.HistoryScanForward

/-! At the central level v, the point and a prefix evaluated
at zero determine each other with a short list on the good event. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {a b u v : ℕ} {T : Set (Path q.R)} (B : Band q φ I l a b T)
include p B

theorem Band.closed {J d : ℕ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (eq : v = a+d) (x : Path q.R) (hx : x ∈ T) {z : ℂ} (hz : z ∈ I) :
    dist (composeMaps (q.map φ) l x z) (q.point φ x) ≤ 2^(J+d)*period v := by
  rw [q.unroll p l x,eq,pow_add,mul_assoc,Clock.shift_period (Nat.le_add_left _ _),
    Nat.add_sub_cancel,mul_comm ((2:ℝ)^J)]
  exact (B.upper x hx _ hz _ (q.point_mem p _)).trans
    (mul_le_mul_of_nonneg_left (cap _ _ hz (q.point_mem p _)) (period_pos _).le)

omit p B in
theorem extra {u v : ℕ} {x y z t : ℂ} (one : dist z x ≤ 2^u*period v)
    (two : dist t y ≤ 2^u*period v) (short : dist z t ≤ 2*period v) :
    dist x y ≤ 2^(u+2)*period v := by
  have A := dist_triangle x z y
  have C := dist_triangle z t y
  have w := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := u)) (period_pos v).le
  rw [pow_add]
  rw [dist_comm z x] at one
  linarith only [one,two,short,A,C,w]

theorem Band.measured {J d : ℕ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (eq : v = a+d) (P : Cells (Path q.R))
    (same : ∀ x y, y ∈ P.atPoint x →
      dist (composeMaps (q.map φ) l x 0) (composeMaps (q.map φ) l y 0) ≤ 2*period v) :
    entropy q.paths univ (q.location p v) P ≤
      ((J:ℝ)+d+4)*2 + (1+q.paths.real Tᶜ*((J:ℝ)+v+2)*2) := by
  rw [show (J:ℝ)+d+4 = ((J+d+2:ℕ):ℝ)+2 by push_cast;ring,←Nat.cast_add]
  refine except q p B.meas (by omega : 0 < J+d+2) _
    (fun x y _ => span q p cap x y) ?_
  intro x hx y hy h
  have origin := interior_subset p.room
  exact extra (B.closed p cap eq x hx origin) (B.closed p cap eq y hy origin) (same _ _ h)

end CutOverlaps.History.Sets.Scan
