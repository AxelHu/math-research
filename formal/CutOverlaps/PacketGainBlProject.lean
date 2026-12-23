import CutOverlaps.PacketGainBlCharts

/-! Project all exceptional zeros onto the real axis. A short
interval avoiding the enlarged projections lies in a single
chart and avoids every discarded zero in that chart. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

open scoped Classical
variable {ε : ℝ} {k : ℕ} {F : unitInterval → ℝ}

def Outside (Z : Finset ℝ) (ε : ℝ) (x : unitInterval) :=
  ∀ z ∈ Z, 2*ε ≤ dist (x:ℝ) z

structure Window (F : unitInterval → ℝ) (x : unitInterval) (r A ε : ℝ) (k : ℕ) : Prop where
  live : ∀ y, dist x y ≤ ε → 0 < F y
  cost : Real.log A - Real.log (F x) ≤ k*price r ε
  stable : ∀ y z, dist x y ≤ ε → dist x z ≤ ε →
    Real.log (F y) - Real.log (F z) ≤ k*speed r ε * dist y z

def Charts.projections (C : Charts r) (Z : unitInterval → Finset ℂ) :=
  C.centers.biUnion fun x => (Z x).image Complex.re

theorem Charts.stay (C : Charts r) (Z : unitInterval → Finset ℂ)
    (small : ε ≤ r/2) {x : unitInterval} (good : Outside (C.projections Z) ε x)
    {y : unitInterval} (mem : y ∈ C.centers) (near : dist x y ≤ r/2)
    (u : unitInterval) (hit : dist x u ≤ ε) : Safe (Z y) (pt y) r ε (pt u) := by
  refine ⟨?_,?_⟩
  · rw [pt_dist]
    exact (dist_triangle_left u y x).trans (by linarith only [hit,near,small])
  intro z hz
  have safe := good z.re (Finset.mem_biUnion.mpr ⟨y,mem,Finset.mem_image_of_mem _ hz⟩)
  have le : dist (x:ℝ) z.re ≤ dist (pt x) z := by
    rw [Real.dist_eq,dist_eq_norm]
    simpa only [sub_re,pt,ofReal_re] using abs_re_le_norm (pt x - z)
  have tri := dist_triangle (pt x) (pt u) z
  rw [pt_dist] at tri
  linarith only [hit,safe,le,tri]

theorem Charts.project (C : Charts r) (hf : Tube f r A) (eq : ∀ x, ‖f (pt x)‖ = F x)
    (ha : 0 < A) (pos : 0 < ε) (small : ε ≤ r/2)
    (w : unitInterval) (anchor : A < (2:ℝ)^k * F w) :
    ∃ S : Finset ℝ, S.card ≤ C.centers.card * (2^C.steps*k) ∧
      ∀ x, Outside S ε x → Window F x r A ε (2^C.steps*k) := by
  rw [←eq] at anchor
  obtain ⟨Z,localize⟩ := C.disks hf ha pos (by linarith) w anchor
  refine ⟨C.projections Z,Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (fun y _ => Finset.card_image_le.trans (localize y).size)).trans_eq (by simp)),?_⟩
  intro x good
  obtain ⟨y,mem,near⟩ := C.dense x
  have safe := C.stay Z small good mem near
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rw [←eq]
    exact (localize y).live _ (safe z hz)
  · rw [←eq]
    exact (localize y).cost _ (safe x (by simpa using pos.le))
  intro z u hz hu
  rw [←eq,←eq u,←pt_dist]
  exact (localize y).oscillation _ _ (safe z hz) (safe u hu)

end DistinctPressure.PacketGain.Localization
