import CutOverlaps.HistoryScanPass

/-! A translation seen in mean gives a detectable change for
one of the two adjacent choices of the clock. The statement
also covers the real branch, with a zero second coefficient. -/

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

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {z : Y → ℂ}

variable {P' Q' v : ℂ → ℂ} {d : ℂ → ℝ}

theorem Column.advance (u : Column I M r ε w c 0) (t : Column I M r ε v d 0)
    (pm : 1 ≤ M) (pr : 0 < r) (tiny : ε ≤ 1) :
    Column I M r ε v d (fun x => (c x:ℂ)*w x) := by
  refine ⟨t.small,t.pos,t.step,t.direction,t.bound,t.rate,?_⟩
  intro x hx y hy
  have k : (1:ℝ) ≤ M := by exact_mod_cast pm
  have s := (u.step y hy).trans (mul_le_of_le_one_left pr.le tiny)
  have h := mul_le_mul (u.bound x hx) (u.direction x hx y hy) dist_nonneg
    (Nat.cast_nonneg (α:=ℝ) M)
  have j := mul_le_mul (u.rate x hx y hy) s (norm_nonneg _) (by positivity)
  have v := mul_le_mul_of_nonneg_right k
    (show 0 ≤ (M:ℝ)*dist x y*r by positivity)
  rw [dist_eq_norm,show (c x:ℂ)*w x - c y*w y =
      (c x:ℂ)*(w x-w y) + (c x-c y:ℝ)*w y by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    ←dist_eq_norm]
  linarith only [h,j,v]

theorem adjacent (u : Column I M r ε w c 0) (u' : Column I M r ε v d 0) (t : Test r g)
    (fit : Fits I K M r e δ P Q w) (fit' : Fits I K M r e δ P' Q' v)
    (pm : 1 ≤ M) (tiny : ε ≤ 1) (sub : K ⊆ I) (cost : expense M*r+8*ε ≤ δ)
    (fine : period L ≤ e) (o : ℂ) (mz : Measurable z) (loc : ∀ y, z y ∈ K)
    (span : ∀ x ∈ K, (c x:ℂ)*w x + (d x:ℂ)*v x = a)
    (high : 8*δ ≤ ∫ x, move a g (z x) ∂μ) :
    Responds μ z o L e (δ/scale M) P Q ∨ Responds μ z o L e (δ/scale M) P' Q' := by
  let B := fun x => (c x:ℂ)*w x
  have b : Column I M r ε v d B := u.advance u' pm t.pos tiny
  have eq (x : Y) :
      move a g (z x) = part g w 0 c (z x) + part g v B d (z x) := by
    rw [move,part,part,← span (z x) (loc x)]
    simp only [B,Pi.zero_apply,add_zero,←add_assoc]
    ring
  simp_rw [eq] at high
  rw [integral_add (u.integrable t mz (fun y => sub (loc y)))
    (b.integrable t mz (fun y => sub (loc y)))] at high
  by_cases h : 4*δ ≤ ∫ x, part g w 0 c (z x) ∂μ
  · exact Or.inl (u.passes t fit tiny sub cost fine o mz loc h)
  exact Or.inr (b.passes t fit' tiny sub cost fine o mz loc (by linarith only [h,high]))

end Walk

end CutOverlaps.History.Sets.Scan
