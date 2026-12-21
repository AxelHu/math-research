import CutOverlaps.SlopeReading
import CutOverlaps.SlopeDiameter
import CutOverlaps.CompatibilityPacking

/-! A single linearized target for each label, scale and actual
tail replaces the remaining list bound. The target need not be a
measurable function of those parameters. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Phase

variable {A 𝕜 K : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {b m l B L M j : ℕ} {θ t : ℝ} {u v : Word A b} {H : Word A m}
    {s : Presentation r.inner K} {label : Cells (Word A l)}
    {rank : Word A l → ℕ} {f : Readout 𝕜 K}

def fits (s : Presentation r.inner K) (θ : ℝ) (M : ℕ)
    (u : Word A b) (H : Word A m) (v : Word A b)
    (y : Path A) (G : Word A l) (z : Path A) :=
  frame u H (G,z) ∈ (s.coding.cell θ M).atPoint (frame v H (G,y))

structure Taylor (s : Presentation r.inner K) (label : Cells (Word A l))
    (θ : ℝ) (M : ℕ) (u : Word A b) (H : Word A m) (v : Word A b)
    (rank : Word A l → ℕ) (j L B : ℕ) (t : ℝ) : Prop where
  upper : ∀ y G z, fits s θ M u H v y G z →
    ‖(s.point z:𝕜) - s.point y‖ ≤ B * period (j-rank G)
  lower : ∀ y G z, fits s θ M u H v y G z →
    period (j-rank G) * tolerance (t*L) ≤ B * ‖(s.point z:𝕜) - s.point y‖
  residual : ∀ y g₀ i, ∃ x : 𝕜, ∀ G ∈ label.atPoint g₀, j-rank G = i →
    ∀ z, fits s θ M u H v y G z →
      ‖((s.point z:𝕜) - s.point y) * scaled g rank G (s.point y) - x‖ ≤ B * period (i+L)

theorem Taylor.packing (h : Taylor s label θ M u H v rank j L B t)
    (bounds : Bands f s rank L B) (high : B*L ≤ j) :
    Packing label (f.cells s L) s.coding θ M u H v (fun G => j-rank G)
      L B (perCell K B (t*L)) := by
  constructor
  · intro y G z same i
    refine (s.upper _ _ i).trans ?_
    rw [dist_comm,Subtype.dist_eq,dist_eq_norm]
    exact h.upper y G z same
  intro y g₀ i U
  let S := {G : Word A l | G ∈ label.atPoint g₀ ∧ j-rank G = i ∧
    ∃ z, (s.coding.cell 0 (i+L)).atPoint z = U ∧ fits s θ M u H v y G z}
  obtain ⟨x,bound⟩ := h.residual y g₀ i
  have localBound : ∀ G ∈ S, ∀ T ∈ S, f.side s y G = f.side s y T →
      ∀ k, |f.vector s y G k - f.vector s y T k| ≤
        extent (angularRadius B) (t*L) * period L := by
    rintro G ⟨hg,gi,z,hz,fitz⟩ T ⟨ht,ti,w,hw,fitw⟩ tag k
    have rg := (bounds.levels G).trans high
    have rt := (bounds.levels T).trans high
    have eq : rank G = rank T := by omega
    have same : w ∈ (s.coding.cell 0 (i+L)).atPoint z := by
      rw [hz,←hw]
      exact Cells.mem _ _
    have close := s.lower _ _ _ (period_pos _).le (Coding.within_of_cell same)
    rw [Subtype.dist_eq,dist_eq_norm] at close
    have err := linear_error (bound G hg gi z fitz) (bound T ht ti w fitw) close (bounds.norm y T)
    have away := h.lower y G z fitz
    rw [gi] at away
    exact (slope_diameter (Nat.cast_nonneg _) away err (bounds.chart y G T eq tag k)).trans
      (mul_le_mul_of_nonneg_right (extent_lower _ _) (period_pos _).le)
  obtain ⟨T,cost,all⟩ := chart_cover (f.vector s y) (f.side s y)
    L (extent (angularRadius B) (t*L)) S localBound
  exact ⟨T,cost,fun G hg gi z hz same => all G ⟨hg,gi,z,hz,same⟩⟩

end CutOverlaps.Angles
