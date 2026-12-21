import CutOverlaps.DerivativeDrop
import CutOverlaps.FirstStop

/-! The first hits of all levels through L in a single segment
of length linear in L. The initial scale is one. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations
open Phase Components TestGeometry

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {β : ℝ} {x : Path A}

theorem initial (live : Z.Nonempty) (g : A → 𝕜 → 𝕜) (x : Path A) :
    scale g Z x 0 = 1 := by
  obtain ⟨z,hz⟩ := live
  have e : ((fun y => ‖deriv (composeMaps g 0 x) y‖) '' Z) = {1} := by
    ext t
    constructor
    · rintro ⟨y,_,rfl⟩
      simp [composeMaps]
    intro ht
    refine ⟨z,hz,?_⟩
    rw [show t = 1 from ht]
    simp [composeMaps]
  rw [scale,e,csSup_singleton]

theorem not_yet (live : Z.Nonempty) (g : A → 𝕜 → 𝕜) (x : Path A)
    (pos : 0 ≤ β) (small : β < 1) (u : ℕ) : β*period u < scale g Z x 0 := by
  have h : period u ≤ 1 := by
    rw [period,tolerance_nat]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [initial live]
  exact (mul_le_of_le_one_right pos h).trans_lt small

variable (d : Distortion.Data g Z) (live : Z.Nonempty)

include d live in
theorem linear_window (pos : 0 < β) :
    ∃ B : ℕ, 0 < B ∧ ∀ x : Path A, ∀ L u : ℕ, u ≤ L →
      scale g Z x (B*(L+1)) ≤ β*period u := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one d.small.1.le d.small.2
  obtain ⟨B,hB,less⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (gt_mem_nhds (lt_min pos (by norm_num : (0:ℝ)<1/2))))).exists
  obtain ⟨b,c⟩ := lt_min_iff.mp less
  refine ⟨B,hB,?_⟩
  intro x L u hu
  refine (scale_bounds d live x _).2.trans ?_
  calc
    _ = d.ρ^B * (d.ρ^B)^L := by rw [pow_mul,pow_succ']
    _ ≤ β * (1/2:ℝ)^L := mul_le_mul b.le
      (pow_le_pow_left₀ (pow_nonneg d.small.1.le B) c.le _) (pow_nonneg (pow_nonneg d.small.1.le _) _) pos.le
    _ = β * period L := by rw [period,tolerance_nat]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mesh_mono hu) pos.le

theorem first_seen {X : Type*} (F : X → ℕ → ℝ) (β : ℝ) {u b : ℕ} {x y : X}
    (ready : F x b ≤ β*period u) (same : ∀ i ≤ b, F x i = F y i) :
    stop (F x) β u = stop (F y) β u := by
  have a := stopped ready
  have c := stopped ((same b le_rfl).symm.le.trans ready)
  rcases lt_trichotomy (stop (F x) β u) (stop (F y) β u) with lt|eq|gt
  · exact ((c.2.2 _ lt).not_ge ((same _ a.1).symm.le.trans a.2.1)).elim
  · exact eq
  · exact ((a.2.2 _ gt).not_ge ((same _ c.1).le.trans c.2.1)).elim

theorem stop_depends (g : A → 𝕜 → 𝕜) (Z : Set 𝕜) {b u : ℕ}
    (window : ∀ x : Path A, scale g Z x b ≤ β*period u) :
    Depends b (fun x => stop (scale g Z x) β u) := by
  intro x y h
  exact first_seen (scale g Z) β (window x) (fun i hi => (scale_depends g Z i).longer hi h)

end CutOverlaps.Continuations
