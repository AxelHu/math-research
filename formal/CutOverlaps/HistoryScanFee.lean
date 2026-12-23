import CutOverlaps.HistoryScanMeasured

/-! Uniform charges for all three uses of a typical scale:
read the row, bound an increment, and read the remaining tail. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {J v : ℕ} {θ : ℝ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (band : Typical q φ I l v n θ)

def fee (J l v n : ℕ) (θ : ℝ) :=
  ((J:ℝ)+3*θ*l*n+4)*2 + (1+θ*((J:ℝ)+v+3)*2)

include cap band in
theorem Typical.forward {t : ℕ} (big : v+l ≤ t) :
    Reliable q p l t v (fee J l v n θ) := by
  obtain ⟨d,T,pay,cut,_,B,rare⟩ := band
  intro P good
  refine (B.measured p cap (Nat.sub_add_cancel (show d ≤ v by omega)).symm
    (listing q P l) ?_).trans ?_
  · intro x y eq
    have origin := interior_subset p.room
    exact (compose_close q p good l x y eq _ origin).trans
      ((Clock.fine_room big).trans (le_mul_of_one_le_left (period_pos _).le (by norm_num)))
  unfold fee
  have small : 0 ≤ θ := measureReal_nonneg.trans rare
  gcongr
  norm_num

include band in
theorem Typical.increment (u J : ℕ) :
    pointPrice q p (u+v) - pointPrice q p u ≤ l*q.limit p + fee J l v n θ := by
  obtain ⟨d,T,pay,cut,_,B,rare⟩ := band
  have inc := B.increment p u d
  have le : d ≤ v := by omega
  rw [Nat.sub_add_cancel le,Nat.cast_sub le,sub_add_cancel] at inc
  refine inc.trans (add_le_add le_rfl ?_)
  unfold fee
  have small : 0 ≤ θ := measureReal_nonneg.trans rare
  have h₁ : (d:ℝ)+3 ≤ (J:ℝ)+3*θ*l*n+4 := by linarith
  have h₂ : (v:ℝ)+3 ≤ (J:ℝ)+v+3 := by linarith
  gcongr

include cap band in
theorem Typical.unread (u : ℕ) :
    pointPrice q p u ≤ entropy q.paths univ (q.location p (v+u))
      (CutOverlaps.words q.R l) + fee J l u n θ := by
  obtain ⟨d,T,pay,_,_,B,rare⟩ := band
  refine (B.unread p cap rfl u).trans (add_le_add le_rfl ?_)
  have small : 0 ≤ θ := measureReal_nonneg.trans rare
  have h₁ : (d:ℝ)+3 ≤ (J:ℝ)+3*θ*l*n+4 := by linarith
  unfold fee
  gcongr
  norm_num


end CutOverlaps.History.Sets.Scan
