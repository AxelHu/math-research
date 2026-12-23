import CutOverlaps.HistoryScanSample

/-! Coordinates are counted jointly. On the real branch the
second coordinate is constant, even on a disconnected domain. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

open Step.Plane

include p in
theorem axis (one : D = 1) (x : Path q.R) : (q.point φ x).im = 0 := by
  obtain ⟨_,_,incl,_⟩ := p.axis one
  obtain ⟨z,_,h⟩ := incl (q.mem p x)
  rw [← h,Complex.ofReal_im]

theorem real_price (one : D = 1) (v : ℕ) {u : ℕ} (le : u ≤ v) :
    Dictionary.price (sampleLaw q p v) (fun x => digit u 0 (samplePoint q p v x).re) =
      pointPrice q p u := by
  have const (x : Sample q p v) : (samplePoint q p v x).im = q.offset p := by
    simp [samplePoint,shifted,offset,axis q p one]
  have e : Dictionary.label (fun x => digit u 0 (samplePoint q p v x).re) =
      Dictionary.label (fun x => pairDigit u (samplePoint q p v x)) := by
    apply Cells.ext
    intro x
    ext y
    change _ = _ ↔ pairDigit u (samplePoint q p v y) = pairDigit u (samplePoint q p v x)
    simp only [pairDigit,Prod.mk.injEq,const,and_true]
  rw [←sample_price q p _ le,Dictionary.price,Dictionary.price,e]

def oscillation (L k : ℕ) :=
  if D = 1 then Step.contrast (sampleLaw q p L)
      (fun y => digit L 0 (samplePoint q p L y).re) (2^k)
  else Step.Plane.contrast (sampleLaw q p L) (fun y => pairDigit L (samplePoint q p L y)) (2^k)

theorem oscillation_le (L k : ℕ) : oscillation q p L k ≤ 1 := by
  unfold oscillation
  split
  · exact Step.contrast_le _ _ (by positivity)
  exact Step.Plane.contrast_le _ _ (by positivity)

theorem telescope (u v : ℕ) :
    (D*v - (pointPrice q p (u+v) - pointPrice q p u)) * Real.log 2 - 10 ≤
      D*∑ k ∈ Finset.range v, oscillation q p (u+v) k := by
  rcases p.shape with ⟨one,_⟩ | ⟨two,_⟩
  · have h := Clock.local_telescope (sampleLaw q p (u+v))
      (fun x => (samplePoint q p (u+v) x).re) u v
    dsimp only at h
    rw [real_price q p one _ le_rfl,real_price q p one _ (Nat.le_add_right _ _)] at h
    simp only [oscillation,if_pos one]
    subst D
    linarith only [h]
  · have h := square_telescope (sampleLaw q p (u+v)) (samplePoint q p (u+v)) u v
    dsimp only [Function.comp_def] at h
    rw [sample_price q p _ le_rfl,sample_price q p _ (Nat.le_add_right _ _)] at h
    have ne : D ≠ 1 := by rw [two]; norm_num
    simp only [oscillation,if_neg ne]
    subst D
    linarith only [h]

end CutOverlaps.History.Sets.Scan
