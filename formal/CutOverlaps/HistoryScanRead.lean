import CutOverlaps.HistoryScanDrift

/-! A deterministic finite reading. For each occupied grid
cell choose one compatible preimage. Errors are paid uniformly
on the entire fibre, with no derivative of the inverse. -/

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

def scale (M : ℕ) := 4*(M:ℝ)+1

theorem scale_pos (M : ℕ) : 0 < scale M := by unfold scale; positivity

structure Fits (I K : Set ℂ) (M : ℕ) (r e δ : ℝ) (P Q w : ℂ → ℂ) : Prop where
  close : ∀ x ∈ K, dist (Q x) (P (x+w x)) ≤ e
  inner : ∀ x ∈ K, x+w x ∈ I
  inverse : ∃ d : ℝ, 0 < d ∧ expense M * (8*e) ≤ δ*d*r ∧
    ∀ x ∈ I, ∀ y ∈ I, d * dist y x ≤ dist (P y) (P x)

theorem grid_close (v : ℕ) (o : ℂ) (h : pairDigit v (x+o) = pairDigit v (y+o)) :
    dist x y ≤ 4*period v := by
  have u := anchor_close v (x+o)
  rw [h] at u
  have z := anchor_close v (y+o)
  rw [←dist_add_right x y o]
  refine (dist_triangle_right _ _ (anchor v (pairDigit v (y+o)))).trans ?_
  linarith only [u,z]

variable (u : Column I M r ε w c b) (t : Test r g) (fit : Fits I K M r e δ P Q w)
include u t fit

theorem Column.read (fine : period L ≤ e) (o : ℂ) :
    ∃ h : GridPoint → ℝ, (∀ j, h j ∈ Icc 0 1) ∧
      ∀ x ∈ I, ∀ y : ℂ, dist y (P x) ≤ 2*e →
        |scale M * h (pairDigit L (y+o)) - (value M w c b g x 0 + 2*M)| ≤ δ := by
  obtain ⟨d,pd,pay,lower⟩ := fit.inverse
  let good (i : GridPoint) (z : ℂ) := z ∈ I ∧
    ∃ y : ℂ, pairDigit L (y+o) = i ∧ dist y (P z) ≤ 2*e
  have pick (i : GridPoint) : ∃ z : ℂ, (∃ t, good i t) → good i z := by
    by_cases h : ∃ t, good i t
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨0,fun g => (h g).elim⟩
  choose z hz using pick
  let H (i : GridPoint) := (value M w c b g (z i) 0 + 2*M)/scale M
  refine ⟨H,?_,?_⟩
  · intro i
    have h := value_bound (w:=w) (c:=c) (b:=b) t M (z i) 0
    unfold H
    exact ⟨div_nonneg (by linarith only [(abs_le.mp h).1]) (scale_pos _).le,
      (div_le_iff₀ (scale_pos _)).mpr (by unfold scale; linarith only [(abs_le.mp h).2])⟩
  intro x hx y hy
  let i := pairDigit L (y+o)
  obtain ⟨mem,Y,Yi,close⟩ := hz i ⟨x,hx,y,rfl,hy⟩
  have gap := grid_close L o (x:=Y) (y:=y) Yi
  have bound : d * dist (z i) x ≤ 8*e := by
    refine (lower x hx (z i) mem).trans ?_
    refine (dist_triangle _ Y _).trans ?_
    rw [dist_comm _ Y]
    refine (add_le_add le_rfl (dist_triangle _ y _)).trans ?_
    linarith only [close,gap,hy,fine]
  unfold H
  rw [mul_div_cancel₀ _ (scale_pos _).ne',add_sub_add_right_eq_sub]
  apply le_of_mul_le_mul_right _ t.pos
  apply le_of_mul_le_mul_left _ pd
  refine (mul_le_mul_of_nonneg_left (u.price t hx mem) pd.le).trans ?_
  linarith only [pay,mul_le_mul_of_nonneg_left bound (expense_nn M)]

end Walk

end CutOverlaps.History.Sets.Scan
