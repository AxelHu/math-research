import CutOverlaps.HistoryScanRead

/-! One column of a clock comparison on the entire support.
The second observation may come from a different nearby
prefix. This is needed for refining the coefficient tree. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components


namespace Walk
open scoped BigOperators

variable {M : ℕ} {s r C ε : ℝ} {g : ℂ → ℝ}

variable {I K : Set ℂ} {w b : ℂ → ℂ} {c : ℂ → ℝ} {x y a : ℂ} {k : ℕ}

open Step.Plane
variable {P Q : ℂ → ℂ} {e δ : ℝ} {L : ℕ}

def part (g : ℂ → ℝ) (w b : ℂ → ℂ) (c : ℂ → ℝ) (x : ℂ) :=
  g (x+b x+(c x:ℂ)*w x) - g (x+b x)

theorem Column.hit (u : Column I M r ε w c b) (t : Test r g) (fit : Fits I K M r e δ P Q w)
    (tiny : ε ≤ 1) (sub : K ⊆ I) (cost : expense M*r+8*ε ≤ δ) (fine : period L ≤ e)
    (o : ℂ) :
    ∃ h : GridPoint → ℝ, (∀ j, h j ∈ Icc 0 1) ∧
      ∀ x ∈ K, ∀ y z : ℂ, dist y (P x) ≤ e → dist z (Q x) ≤ e →
        (part g w b c x - 3*δ)/scale M ≤ h (pairDigit L (z+o)) - h (pairDigit L (y+o)) := by
  obtain ⟨h,bound,read⟩ := u.read t fit fine o
  refine ⟨h,bound,?_⟩
  intro x hx y z hy hz
  have p := read x (sub hx) y (hy.trans (by linarith only [dist_nonneg (x:=y) (y:=P x),hy]))
  have q := read _ (fit.inner x hx) z ((dist_triangle z (Q x) _).trans
    ((add_le_add hz (fit.close x hx)).trans_eq (two_mul _).symm))
  have e := (u.error t tiny (sub hx) (fit.inner x hx)).trans cost
  rw [div_le_iff₀ (scale_pos _),part]
  linarith only [(abs_le.mp e).1,(abs_le.mp p).2,(abs_le.mp q).1]

end Walk

end CutOverlaps.History.Sets.Scan
