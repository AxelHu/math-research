import CutOverlaps.HistoryScanRecover

/-! A one-record report gives a uniform approximation to the
whole row by replacement of letters, including endpoints. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

include p

theorem keeps (a : q.R) : MapsTo (q.map φ a) I I := by
  obtain ⟨g⟩ := Disks.ground p
  exact g.stays _

theorem row_keeps (x : Path q.R) (l : ℕ) : MapsTo (composeMaps (q.map φ) l x) I I := by
  obtain ⟨g⟩ := Disks.ground p
  rw [←q.row_path]
  exact g.stays _

theorem compose_close {P : q.R → ℕ} {t : ℕ} (h : Forward q φ I P t)
    (l : ℕ) : q.Uniform φ I (listing q P l) l (l * period t) := by
  induction l with
  | zero =>
    intro x y _ z _
    simp [composeMaps]
  | succ l ih =>
    intro x y eq z hz
    have same : P ∘ block 0 (l+1) y = P ∘ block 0 (l+1) x := eq
    have before : y ∈ (listing q P l).atPoint x :=
      show P ∘ block 0 l y = P ∘ block 0 l x from funext fun j => congrFun same j.castSucc
    have end' : P (x l) = P (y l) := by
      simpa [block] using congrFun same.symm (Fin.last l)
    let u := q.map φ (x l) z
    have hu := keeps q p (x l) hz
    have hv := keeps q p (y l) hz
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle _ (composeMaps (q.map φ) l y u) _).trans
      (add_le_add (ih x y before _ hu) ((q.weak p _ y hu hv).trans (h _ _ end' _ hz)))

theorem span {J v : ℕ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (x y : Path q.R) : dist (q.point φ x) (q.point φ y) ≤ 2^(J+v)*period v := by
  rw [pow_add,mul_assoc,Clock.shift_period le_rfl,Nat.sub_self]
  simpa only [period,tolerance_nat,pow_zero,mul_one] using cap _ _ (q.point_mem p x) (q.point_mem p y)


end CutOverlaps.History.Sets.Scan
